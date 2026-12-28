-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Spin.Imports
@[expose] public section
noncomputable section
open Filter Topology Finset
namespace Spin

theorem squeeze_gap_law (g m : ℝ → ℝ) (c : ℝ)
    (hl : Tendsto (fun b => -Real.log (g b) / b) atTop (𝓝 c))
    (hg : ∀ b, 0 < b → 0 < g b)
    (hm : ∀ b, 0 < b → g b ≤ m b ∧ m b ≤ 2 * g b) :
    Tendsto (fun b => -Real.log (m b) / b) atTop (𝓝 c) := by
  have hz : Tendsto (fun b : ℝ => Real.log 2 / b) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_id
  have hlow :
      Tendsto (fun b => -Real.log (g b) / b - Real.log 2 / b)
        atTop (𝓝 c) := by
    simpa only [sub_zero] using hl.sub hz
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' hlow hl
  · filter_upwards [eventually_gt_atTop (0 : ℝ)] with b hb
    have hgb : 0 < g b := hg b hb
    have hmb : 0 < m b := lt_of_lt_of_le hgb (hm b hb).1
    have hlog : Real.log (m b) ≤ Real.log 2 + Real.log (g b) := by
      calc
        Real.log (m b) ≤ Real.log (2 * g b) :=
          Real.log_le_log hmb (hm b hb).2
        _ = Real.log 2 + Real.log (g b) :=
          Real.log_mul (by norm_num : (2 : ℝ) ≠ 0) (ne_of_gt hgb)
    calc
      -Real.log (g b) / b - Real.log 2 / b =
          -(Real.log 2 + Real.log (g b)) / b := by ring
      _ ≤ -Real.log (m b) / b :=
        div_le_div_of_nonneg_right (neg_le_neg hlog) (le_of_lt hb)
  · filter_upwards [eventually_gt_atTop (0 : ℝ)] with b hb
    exact div_le_div_of_nonneg_right
      (neg_le_neg (Real.log_le_log (hg b hb) (hm b hb).1))
      (le_of_lt hb)

end Spin
