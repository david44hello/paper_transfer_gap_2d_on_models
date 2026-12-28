-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Spin.Imports
public import Spin.SphereModel
public import Spin.Realization
@[expose] public section
noncomputable section
open Filter Topology Finset
namespace Spin

open MeasureTheory
open scoped ComplexConjugate
namespace Bond

variable {N k : ℕ} [NeZero N] {I : Type} [Fintype I]

def evalWord (k : ℕ) (w : Word N) : C(Vertex k → UnitSpin N,ℂ) :=
  (w.map fun p => (sphereSites N (Vertex k)).comp (wrap k p.1) p.2).prod

def wave (k : ℕ) (w : I → Word N) (c : I → ℂ) : C(Vertex k → UnitSpin N,ℂ) :=
  ∑ i, c i • evalWord k (w i)

omit [NeZero N] in
private theorem star_evalWord (k : ℕ) (w : Word N) : star (evalWord k w) = evalWord k w := by
  unfold evalWord
  induction w with
  | nil => simp
  | cons p w ih =>
    have h : star ((sphereSites N (Vertex k)).comp (wrap k p.1) p.2) =
        (sphereSites N (Vertex k)).comp (wrap k p.1) p.2 := by
      apply ContinuousMap.ext
      intro x
      exact Complex.conj_ofReal ((sphereSites N (Vertex k)).coord (wrap k p.1) p.2 x)
    rw [List.map_cons, List.prod_cons, star_mul, ih, h, mul_comm]

omit [NeZero N] in
theorem wave_expand (L : C(Vertex k → UnitSpin N,ℂ) →ₗ[ℂ] ℂ)
    (u v : I → Word N) (c : I → ℂ) :
    L (star (wave k u c) * wave k v c) =
      ∑ i, ∑ j, (conj (c i) * c j) * L (evalWord k (u i ++ v j)) := by
  unfold wave
  rw [star_sum, Finset.sum_mul, map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [star_smul, star_evalWord, Finset.mul_sum, map_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [smul_mul_smul_comm, map_smul, smul_eq_mul]
  unfold evalWord
  rw [List.map_append, List.prod_append]
  rfl

theorem expect_re_nonneg {X : Type} [TopologicalSpace X] [CompactSpace X]
    [MeasurableSpace X] [BorelSpace X] (μ : Measure X) [IsProbabilityMeasure μ]
    (a : C(X,ℝ)) (ha : ∀ x, 0 < a x) {g : C(X,ℂ)} (hg : 0 ≤ (raw μ a g).re) :
    0 ≤ (expect μ a g).re := by
  have hz : raw μ a 1 = Complex.ofReal (∫ x, a x ∂μ) := by
    change (∫ x, (a x : ℂ) * (1 : ℂ) ∂μ) = _
    simp only [mul_one, integral_complex_ofReal]
  have hpos := raw_pos μ a ha
  rw [hz, Complex.ofReal_re] at hpos
  change 0 ≤ ((raw μ a 1)⁻¹ * raw μ a g).re
  rw [hz, ← Complex.ofReal_inv, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
    zero_mul, sub_zero]
  exact mul_nonneg (inv_nonneg.mpr hpos.le) hg

/-- Positivity for the unnormalized bond test gives the finite moment inequality. -/
theorem wave_nonneg {β : ℝ} (hβ : 0 < β) (w : I → Future N) (c : I → ℂ)
    (hp : (raw (productLaw (Vertex k) (sphereLaw N)) ((torus k β hβ).weight (sphereSites N (Vertex k)))
      (star (wave k (fun i => reflect (w i)) c) * wave k (fun i => advance 1 (w i)) c)).re ≥ 0) :
    let m := finiteMom (torus k β hβ) (sphereSites N (Vertex k))
        (productLaw (Vertex k) (sphereLaw N)) (wrap k)
    0 ≤ (∑ i, ∑ j, (conj (c i) * c j) * m (reflect (w i) ++ advance 1 (w j))).re := by
  have h := expect_re_nonneg (productLaw (Vertex k) (sphereLaw N)) _
    ((torus k β hβ).pos (sphereSites N (Vertex k))) hp
  rw [wave_expand] at h
  exact h

end Bond
end Spin
