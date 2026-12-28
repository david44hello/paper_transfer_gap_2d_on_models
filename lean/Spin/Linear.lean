-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Spin.Definitions
public import Spin.Imports
@[expose] public section
noncomputable section
open Filter Topology Finset
namespace Spin

open MeasureTheory
variable {X : Type} [TopologicalSpace X] [CompactSpace X] [MeasurableSpace X] [BorelSpace X]

private theorem raw_one (μ : Measure X) [IsFiniteMeasure μ] (w : C(X,ℝ)) :
    raw μ w 1 = Complex.ofReal (∫ x, w x ∂μ) := by
  change (∫ x, (w x : ℂ) * (1 : ℂ) ∂μ) = _
  simp only [mul_one, integral_complex_ofReal]

theorem raw_pos (μ : Measure X) [IsProbabilityMeasure μ] (w : C(X,ℝ)) (hw : ∀ x, 0 < w x) :
    0 < (raw μ w 1).re := by
  rw [raw_one, Complex.ofReal_re]
  have hi : Integrable (fun x => w x) μ := integrableOfContinuous μ w.continuous
  have hs : Function.support (fun x => w x) = Set.univ :=
    Set.eq_univ_of_forall fun x => (hw x).ne'
  rw [integral_pos_iff_support_of_nonneg (fun x => (hw x).le) hi, hs, measure_univ]
  exact zero_lt_one

theorem expect_one (μ : Measure X) [IsProbabilityMeasure μ] (w : C(X,ℝ)) (hw : ∀ x, 0 < w x) :
    expect μ w 1 = 1 := by
  have hne : raw μ w 1 ≠ 0 := by
    intro h
    have hp := raw_pos μ w hw
    simp [h] at hp
  change (raw μ w 1)⁻¹ * raw μ w 1 = 1
  exact inv_mul_cancel₀ hne

theorem expect_bound (μ : Measure X) [IsProbabilityMeasure μ] (w : C(X,ℝ)) (hw : ∀ x, 0 < w x)
    (g : C(X,ℂ)) (hg : ∀ x, ‖g x‖ ≤ 1) : ‖expect μ w g‖ ≤ 1 := by
  have hp := raw_pos μ w hw
  rw [raw_one, Complex.ofReal_re] at hp
  change ‖(raw μ w 1)⁻¹ * raw μ w g‖ ≤ 1
  rw [norm_mul, norm_inv, raw_one, Complex.norm_real, Real.norm_eq_abs,
    abs_of_pos hp, inv_mul_le_iff₀ hp, mul_one]
  change ‖∫ x, (w x : ℂ) * g x ∂μ‖ ≤ ∫ x, w x ∂μ
  refine norm_integral_le_of_norm_le (integrableOfContinuous μ w.continuous) ?_
  refine Eventually.of_forall fun x => ?_
  rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (hw x)]
  exact mul_le_of_le_one_right (hw x).le (hg x)

end Spin
