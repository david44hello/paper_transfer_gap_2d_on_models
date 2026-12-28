-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Spin.Inputs.Rotor
public import Spin.Axes
public import Spin.Convert
public import Spin.Symmetry
public import Spin.Stab
public import Spin.RayBridge
public import Spin.Compare
@[expose] public section
noncomputable section
open Filter Topology Finset
namespace Spin
open MeasureTheory
variable {N : ℕ} {V E X ι : Type} [Fintype E]
  [TopologicalSpace X] [CompactSpace X] [MeasurableSpace X] [BorelSpace X]
  [DecidableEq ι]

variable (G : Graph V E) (s : Spins N V X) (μ : Measure X) [IsProbabilityMeasure μ]
  (o : Fin N) (x : ι → V)

/-- Lemma 2.2. Each restriction has real coefficients, has no zero with all
imaginary parts positive, and satisfies the two-variable determinant test
after arbitrary real specialization of the other variables. -/
theorem lemma_three (hN : 2 ≤ N) (hs : SignedSymmetry s μ)
    (hd : DAmbrosio ι G s μ o) (v : ι → Fin N → ℝ)
    (hv : ∀ i, v i o = 0) (hb : ∀ i, ∑ a, v i a ^ 2 ≤ 1) :
    let m := moment G s μ o x v
    let f := fun S => (m S).re
    (∀ S, (m S).im = 0) ∧
    (∀ L : Finset ι, ∀ z : ι → ℂ, (∀ i ∈ L, 0 < (z i).im) → poly L m z ≠ 0) ∧
    (∀ (K : Finset ι) (a b : ι), a ∉ K → b ∉ K → a ≠ b → ∀ z,
       evalSub K f z * evalSub K (fun S => f (insert a (insert b S))) z ≤
         evalSub K (fun S => f (insert a S)) z * evalSub K (fun S => f (insert b S)) z) := by
  intro m f
  have hm : ∀ S, (m S).im = 0 := letter_real G s μ hs o x v hv
  have hst : ∀ L : Finset ι, ∀ z : ι → ℂ, (∀ i ∈ L, 0 < (z i).im) → poly L m z ≠ 0 := by
    intro L
    apply stability G s μ L (fun i => letter o (s.comp (x i)) (v i))
    filter_upwards [small_couplings G] with n hn
    intro z hz
    simp_rw [field_convert]
    exact hd hN n hn.1 hn.2 L x v hv hb (fun i => -Complex.I * z i)
      (fun i hi => by simpa using hz i hi)
  refine ⟨hm, hst, ray_of_stable f ?_⟩
  have eq : (fun S => (f S : ℂ)) = m := by
    funext S
    apply Complex.ext
    · rfl
    · exact (hm S).symm
  rw [eq]
  exact hst

private theorem charged_cov (hN : 2 ≤ N) (hs : SignedSymmetry s μ)
    (hd : DAmbrosio ι G s μ o) (v : ι → Fin N → ℝ)
    (hv : ∀ i, v i o = 0) (hb : ∀ i, ∑ a, v i a ^ 2 ≤ 1)
    (I J : Finset ι) (hIJ : Disjoint I J) (t : ℝ) (ht : 0 ≤ t)
    (hp : ∀ i ∈ I, ∀ j ∈ J, ‖twoPoint G s μ o (x i) (x j)‖ ≤ t) :
    let m := moment G s μ o x v
    ‖m (I ∪ J) - m I * m J‖ ≤ budget (I.card + J.card) * t := by
  intro m
  obtain ⟨him, _, ray⟩ := lemma_three G s μ o x hN hs hd v hv hb
  let f (S : Finset ι) := (m S).re
  have hr (S : Finset ι) : (f S : ℂ) = m S := Complex.ext rfl (him S).symm
  have eq (A B C : Finset ι) : |f A - f B * f C| = ‖m A - m B * m C‖ := by
    rw [← hr A, ← hr B, ← hr C, ← Complex.ofReal_mul, ← Complex.ofReal_sub,
      Complex.norm_real, Real.norm_eq_abs]
  rw [← eq]
  refine compare_coeff I J hIJ f t ht ?_ ?_ ?_ ray
  · simp only [f, m, moment, prod_empty, expect_one μ _ (G.pos s), Complex.one_re]
  · intro S
    rw [← Real.norm_eq_abs, ← Complex.norm_real, hr]
    apply expect_bound μ _ (G.pos s)
    intro y
    rw [prod_apply, norm_prod]
    exact prod_le_one₀ (fun _ _ => norm_nonneg _) fun i _ =>
      norm_letter s (x i) o (v i) (hv i) (hb i) y
  · intro i hi j hj
    have hij : i ≠ j := ne_of_mem_of_not_mem hi (disjoint_right.mp hIJ hj)
    rw [eq]
    simp only [m, moment, prod_insert (notMem_singleton.mpr hij), prod_singleton]
    rw [mean_letter _ _ _ _ (coord_zero G s μ hs (x i)), zero_mul, sub_zero,
      pair_letters _ _ _ _ _ _ (hv i) (hv j) (coord_pair G s μ hs o (x i) (x j)), norm_mul]
    refine mul_le_mul ?_ (hp i hi j hj) (norm_nonneg _) (by norm_num)
    refine (norm_sub_le _ _).trans ?_
    rw [norm_one, Complex.norm_real, Real.norm_eq_abs]
    linarith [dot_bound (v i) (v j) (hb i) (hb j)]

/-- The finite-graph estimate with any common upper bound on the cross
correlations. This form also permits an empty side. -/
theorem mono_le (hN : 2 ≤ N) (hs : SignedSymmetry s μ)
    (hd : DAmbrosio ι G s μ o) (a : ι → Fin N)
    (I J : Finset ι) (hIJ : Disjoint I J) (t : ℝ) (ht : 0 ≤ t)
    (hp : ∀ i ∈ I, ∀ j ∈ J, ‖twoPoint G s μ o (x i) (x j)‖ ≤ t) :
    let M := fun S => expect μ (G.weight s) (monomial s x a S)
    ‖M (I ∪ J) - M I * M J‖ ≤ budget (I.card + J.card) * t := by
  choose v w hv hb hw hu using fun i => axes s (x i) o (a i)
  apply convert_bound (expect μ (G.weight s)) I J hIJ (fun i => s.comp (x i) (a i))
    (fun i b => letter o (s.comp (x i)) (v i b)) w hw hu _ (by unfold budget; positivity)
  intro σ
  exact charged_cov G s μ o x hN hs hd (fun i => v i (σ i)) (fun i => hv i (σ i))
    (fun i => hb i (σ i)) I J hIJ t ht hp

/-- Theorem 2.1. The labels need not specify distinct sites or distinct coordinates. -/
theorem theorem_two (hN : 2 ≤ N) (hs : SignedSymmetry s μ)
    (hd : DAmbrosio ι G s μ o) (a : ι → Fin N)
    (I J : Finset ι) (hI : I.Nonempty) (hJ : J.Nonempty) (hIJ : Disjoint I J) :
    let M := fun S => expect μ (G.weight s) (monomial s x a S)
    let t := (I ×ˢ J).sup' (hI.product hJ)
      (fun p => ‖twoPoint G s μ o (x p.1) (x p.2)‖)
    ‖M (I ∪ J) - M I * M J‖ ≤ 64 ^ (I.card + J.card) *
        ((I.card + J.card).factorial : ℝ) * t := by
  intro M t
  have hp : ∀ i ∈ I, ∀ j ∈ J, ‖twoPoint G s μ o (x i) (x j)‖ ≤ t :=
    fun i hi j hj => le_sup' (fun p => ‖twoPoint G s μ o (x p.1) (x p.2)‖)
      (mem_product.mpr ⟨hi, hj⟩ : (i,j) ∈ I ×ˢ J)
  obtain ⟨i,hi⟩ := hI
  obtain ⟨j,hj⟩ := hJ
  exact mono_le G s μ o x hN hs hd a I J hIJ t ((norm_nonneg _).trans (hp i hi j hj)) hp

end Spin
