-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Spin.Imports
@[expose] public section
noncomputable section
open Filter Topology Finset
namespace Spin

theorem log_rate (G : ℕ → ℝ) (r : ℝ)
    (hr : 0 < r) (hG : ∀ n, 0 < G n)
    (ht : Tendsto (fun n : ℕ => (G n) ^ ((n : ℝ)⁻¹)) atTop (𝓝 r)) :
    Tendsto (fun n : ℕ => -Real.log (G n) / n) atTop (𝓝 (-Real.log r)) := by
  convert (ht.log (ne_of_gt hr)).neg using 1
  funext n
  rw [Real.log_rpow (hG n), div_eq_mul_inv]
  ring

theorem sq_rate_le (G : ℕ → ℝ) (r ρ : ℝ)
    (hρ : 0 ≤ ρ) (hG : ∀ n, 0 < G n)
    (ht : Tendsto (fun n : ℕ => (G n) ^ ((n : ℝ)⁻¹)) atTop (𝓝 r))
    (hb : ∀ n : ℕ, 0 < n → G n ^ 2 ≤ ρ ^ n) :
    r ^ 2 ≤ ρ := by
  have hbound :
      ∀ᶠ n : ℕ in atTop, ((G n) ^ ((n : ℝ)⁻¹)) ^ 2 ≤ ρ := by
    filter_upwards [eventually_gt_atTop (0 : ℕ)] with n hn
    have hn0 : (n : ℝ) ≠ 0 := by
      exact_mod_cast (ne_of_gt hn)
    have hpow :
        (G n ^ 2 : ℝ) ^ ((n : ℝ)⁻¹) ≤
          (ρ ^ n : ℝ) ^ ((n : ℝ)⁻¹) :=
      Real.rpow_le_rpow (sq_nonneg (G n)) (hb n hn)
        (inv_nonneg.mpr (Nat.cast_nonneg n))
    have hleft :
        (G n ^ 2 : ℝ) ^ ((n : ℝ)⁻¹) =
          ((G n) ^ ((n : ℝ)⁻¹)) ^ (2 : ℕ) := by
      simp only [← Real.rpow_natCast, ← Real.rpow_mul (hG n).le, mul_comm]
    have hright :
        (ρ ^ n : ℝ) ^ ((n : ℝ)⁻¹) = ρ := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hρ,
        mul_inv_cancel₀ hn0, Real.rpow_one]
    rw [hleft, hright] at hpow
    exact hpow
  exact le_of_tendsto (ht.pow 2) hbound

end Spin
