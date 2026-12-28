-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Spin.BondLimit
@[expose] public section
noncomputable section
open Filter Topology Finset
namespace Spin

open scoped ComplexConjugate

/-- A complex matrix whose quadratic forms are all real is Hermitian. -/
theorem hermitian_of_real {A : Type} (K : A → A → ℂ)
    (h : ∀ (I : Type) [Fintype I] (w : I → A) (c : I → ℂ),
      (∑ i, ∑ j, conj (c i) * c j * K (w i) (w j)).im = 0) :
    ∀ a b, conj (K a b) = K b a := by
  intro a b
  have h1 := h Bool (fun i => if i then a else b) (fun _ => 1)
  have hi := h Bool (fun i => if i then a else b) (fun i => if i then Complex.I else 1)
  have ha := h Unit (fun _ => a) (fun _ => 1)
  have hb := h Unit (fun _ => b) (fun _ => 1)
  simp [Complex.mul_im] at h1 hi ha hb
  apply Complex.ext <;> simp only [Complex.conj_re, Complex.conj_im] <;> linarith

theorem site_gram_limit {N : ℕ} [NeZero N] {M : Moments N} {β : ℝ} (hβ : 0 < β) (L : SquareLimit M hβ)
    (h : ∀ (I : Type) [Fintype I] (w : I → Future N) (c : I → ℂ) (k : ℕ),
      (∀ i, ∀ a ∈ w i, a.1.1 < k + 2) →
      let m := finiteMom (torus k β hβ) (sphereSites N (Vertex k))
        (productLaw (Vertex k) (sphereLaw N)) (wrap k)
      let z := ∑ i, ∑ j, (conj (c i) * c j) * m (reflect (w i) ++ advance 0 (w j))
      0 ≤ z.re ∧ z.im = 0) :
    (∀ w z, conj (M (reflect w ++ advance 0 z)) = M (reflect z ++ advance 0 w)) ∧
      ReflectionPositive M 0 := by
  obtain ⟨size, hg, hl⟩ := L
  have hlim (I : Type) [Fintype I] (w : I → Future N) (c : I → ℂ) :
      let z := ∑ i, ∑ j, (conj (c i) * c j) * M (reflect (w i) ++ advance 0 (w j))
      0 ≤ z.re ∧ z.im = 0 := by
    have hfit : ∀ᶠ n in atTop, ∀ i, ∀ a ∈ w i, a.1.1 < size n + 2 := by
      refine Filter.eventually_all.mpr fun i => (w i).finite_toSet.eventually_all.mpr fun a _ => ?_
      filter_upwards [hg.eventually (eventually_ge_atTop a.1.1)] with n hn
      exact hn.trans_lt (Nat.lt_add_of_pos_right (by decide))
    let F (k : ℕ) := finiteMom (torus k β hβ) (sphereSites N (Vertex k))
      (productLaw (Vertex k) (sphereLaw N)) (wrap k)
    let Q (m : Moments N) :=
      ∑ i, ∑ j, (conj (c i) * c j) * m (reflect (w i) ++ advance 0 (w j))
    have hQ : Tendsto (fun n => Q (F (size n))) atTop (𝓝 (Q M)) := by
      unfold Q
      refine tendsto_finsetSum _ fun i _ => tendsto_finsetSum _ fun j _ => ?_
      exact (hl (reflect (w i) ++ advance 0 (w j))).const_mul _
    exact ⟨ge_of_tendsto ((Complex.continuous_re.tendsto _).comp hQ)
        (hfit.mono fun n hn => (h I w c (size n) hn).1),
      tendsto_nhds_unique (((Complex.continuous_im.tendsto _).comp hQ).congr'
        (hfit.mono fun n hn => (h I w c (size n) hn).2)) tendsto_const_nhds⟩
  exact ⟨hermitian_of_real (fun w z => M (reflect w ++ advance 0 z))
    (fun I _ w c => (hlim I w c).2), fun I _ w c => (hlim I w c).1⟩

end Spin
