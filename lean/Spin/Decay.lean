-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Spin.Imports
@[expose] public section
noncomputable section
open Filter Topology Finset
namespace Spin

theorem root_decay_le (G : ℕ → ℝ) (r C q : ℝ)
    (hC : 0 < C) (hq : 0 < q) (hG : ∀ n, 0 ≤ G n)
    (ht : Tendsto (fun n : ℕ => (G n) ^ ((n : ℝ)⁻¹)) atTop (𝓝 r))
    (hb : ∀ n : ℕ, G n ≤ C * q ^ n) : r ≤ q := by
  have hinv :
      Tendsto (fun n : ℕ => (n : ℝ)⁻¹) atTop (𝓝 (0 : ℝ)) :=
    tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop
  have hpow :
      Tendsto (fun n : ℕ => C ^ ((n : ℝ)⁻¹)) atTop (𝓝 (1 : ℝ)) := by
    have hexp :
        Tendsto (fun n : ℕ => Real.exp (Real.log C * (n : ℝ)⁻¹))
          atTop (𝓝 (Real.exp (Real.log C * 0))) :=
      (Real.continuous_exp.tendsto _).comp
        (tendsto_const_nhds.mul hinv)
    simpa only [Real.rpow_def_of_pos hC, mul_zero, Real.exp_zero] using hexp
  have hbound :
      Tendsto (fun n : ℕ => C ^ ((n : ℝ)⁻¹) * q) atTop (𝓝 q) := by
    simpa only [one_mul] using hpow.mul_const q
  have hroot :
      ∀ᶠ n : ℕ in atTop,
        (G n) ^ ((n : ℝ)⁻¹) ≤ C ^ ((n : ℝ)⁻¹) * q := by
    filter_upwards [eventually_ge_atTop 1] with n hn
    have hn0 : (n : ℝ) ≠ 0 := by
      have hnpos : 0 < n := by omega
      exact_mod_cast (ne_of_gt hnpos)
    have hqroot : (q ^ n : ℝ) ^ ((n : ℝ)⁻¹) = q := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul (le_of_lt hq),
        mul_inv_cancel₀ hn0, Real.rpow_one]
    calc
      (G n) ^ ((n : ℝ)⁻¹) ≤ (C * q ^ n) ^ ((n : ℝ)⁻¹) :=
        Real.rpow_le_rpow (hG n) (hb n) (by positivity)
      _ = C ^ ((n : ℝ)⁻¹) * q := by
        rw [Real.mul_rpow (le_of_lt hC) (pow_nonneg (le_of_lt hq) n),
          hqroot]
  exact le_of_tendsto_of_tendsto ht hbound hroot

end Spin
