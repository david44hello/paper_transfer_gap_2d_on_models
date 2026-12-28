-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Spin.Imports
public import Spin.Plane
public import Spin.Root
public import Spin.Sector
@[expose] public section
noncomputable section
open Filter Topology Finset
namespace Spin

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- The zeroth probe moment supplies the limiting squared norm in the sector bound. -/
theorem probe_lower (T : H →L[ℂ] H) (U : Submodule ℂ H) (hU : ∀ x ∈ U, T x ∈ U)
    (P : ℕ → H) (hP : ∀ R, P R ∈ U) (N : ℕ) (hN : 1 ≤ N)
    (G : ℕ → ℝ) (r : ℝ) (hG : ∀ n, 0 < G n) (h0 : G 0 = (N : ℝ)⁻¹)
    (ht : Tendsto (fun n : ℕ => (G n) ^ ((n : ℝ)⁻¹)) atTop (𝓝 r))
    (hl : ∀ n : ℕ, Tendsto (fun R => inner ℂ (P R) ((T ^ n) (P R))) atTop
      (𝓝 ((N : ℂ) * (G n : ℂ) ^ 2))) :
    r ^ 2 ≤ sectorNorm T U := by
  have hN' : (1 : ℝ) ≤ N := by exact_mod_cast hN
  have hρ : 0 ≤ sectorNorm T U := norm_nonneg (T.comp U.subtypeL)
  have hm (n : ℕ) :
      Tendsto (fun R => ‖inner ℂ (P R) ((T ^ n) (P R))‖) atTop
        (𝓝 ((N : ℝ) * G n ^ 2)) := by
    simpa only [norm_mul, Complex.norm_natCast, norm_pow, Complex.norm_of_nonneg (hG n).le]
      using (hl n).norm
  have hp : Tendsto (fun R => ‖P R‖ ^ 2) atTop (𝓝 ((N : ℝ)⁻¹)) := by
    have hmass : (N : ℝ) * G 0 ^ 2 = (N : ℝ)⁻¹ := by
      rw [h0, sq, ← mul_assoc, mul_inv_cancel₀ (zero_lt_one.trans_le hN').ne', one_mul]
    simpa only [pow_zero, ContinuousLinearMap.one_def, ContinuousLinearMap.id_apply,
      ← inner_self_re_eq_norm, inner_self_eq_norm_sq, hmass] using hm 0
  refine sq_rate_le G r (sectorNorm T U) hρ hG ht ?_
  intro n _
  calc
    G n ^ 2 ≤ (N : ℝ) * G n ^ 2 := le_mul_of_one_le_left (sq_nonneg _) hN'
    _ ≤ (N : ℝ)⁻¹ * sectorNorm T U ^ n :=
      le_of_tendsto_of_tendsto (hm n) (hp.mul_const (sectorNorm T U ^ n))
        (Eventually.of_forall fun R => sector_moment T U hU (P R) (hP R) n)
    _ ≤ sectorNorm T U ^ n :=
      mul_le_of_le_one_left (pow_nonneg hρ n) (inv_le_one_of_one_le₀ hN')

end Spin
