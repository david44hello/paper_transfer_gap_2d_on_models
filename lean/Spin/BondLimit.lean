-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Spin.Imports
public import Spin.Realization
public import Spin.SphereModel
@[expose] public section
noncomputable section
open Filter Topology Finset
namespace Spin

open scoped ComplexConjugate

/-- Bond reflection positivity passes to the square limit since every finite
family of future words eventually fits in the positive half of the torus. -/
theorem bond_limit {N : ℕ} [NeZero N] {M : Moments N} {β : ℝ} (hβ : 0 < β) (L : SquareLimit M hβ)
    (h : ∀ (I : Type) [Fintype I] (w : I → Future N) (c : I → ℂ) (k : ℕ),
      (∀ i, ∀ a ∈ w i, a.1.1 < k + 2) →
      let m := finiteMom (torus k β hβ) (sphereSites N (Vertex k))
        (productLaw (Vertex k) (sphereLaw N)) (wrap k)
      0 ≤ (∑ i, ∑ j, (conj (c i) * c j) * m (reflect (w i) ++ advance 1 (w j))).re) :
    ReflectionPositive M 1 := by
  obtain ⟨size, hg, hl⟩ := L
  intro I _ w c
  have hfit : ∀ᶠ n in atTop, ∀ i, ∀ a ∈ w i, a.1.1 < size n + 2 := by
    refine Filter.eventually_all.mpr fun i => (w i).finite_toSet.eventually_all.mpr fun a _ => ?_
    filter_upwards [hg.eventually (eventually_ge_atTop a.1.1)] with n hn
    exact hn.trans_lt (Nat.lt_add_of_pos_right (by decide))
  let F (k : ℕ) := finiteMom (torus k β hβ) (sphereSites N (Vertex k))
    (productLaw (Vertex k) (sphereLaw N)) (wrap k)
  let Q (m : Moments N) :=
    ∑ i, ∑ j, (conj (c i) * c j) * m (reflect (w i) ++ advance 1 (w j))
  have hQ : Tendsto (fun n => Q (F (size n))) atTop (𝓝 (Q M)) := by
    unfold Q
    refine tendsto_finsetSum _ fun i _ => tendsto_finsetSum _ fun j _ => ?_
    exact (hl (reflect (w i) ++ advance 1 (w j))).const_mul _
  refine ge_of_tendsto ((Complex.continuous_re.tendsto _).comp hQ) ?_
  exact hfit.mono fun n hn => h I w c (size n) hn

end Spin
