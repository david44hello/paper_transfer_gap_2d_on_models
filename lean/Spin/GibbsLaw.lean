-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Spin.Imports
@[expose] public section
noncomputable section
open Filter Topology Finset
namespace Spin

open MeasureTheory

variable {X : Type} [TopologicalSpace X] [CompactSpace X] [MeasurableSpace X] [BorelSpace X]

/-- The probability law obtained by weighting μ by w and dividing by its total weight. -/
def gibbsLaw (μ : Measure X) [IsProbabilityMeasure μ] (w : C(X,ℝ)) (hw : ∀ x, 0 < w x) :
    ProbabilityMeasure X := by
  refine ⟨(ENNReal.ofReal (∫ x, w x ∂μ))⁻¹ • μ.withDensity (fun x => ENNReal.ofReal (w x)),
    ⟨?_⟩⟩
  have hi : Integrable w μ := w.continuous.integrable_of_hasCompactSupport (.of_compactSpace _)
  have hZ : 0 < ∫ x, w x ∂μ := by
    rw [integral_pos_iff_support_of_nonneg (fun x => (hw x).le) hi,
      Function.support_eq_univ (fun x => (hw x).ne'), measure_univ]
    exact zero_lt_one
  rw [smul_apply, smul_eq_mul, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
    ← ofReal_integral_eq_lintegral_ofReal hi (ae_of_all μ fun x => (hw x).le)]
  exact ENNReal.inv_mul_cancel (ENNReal.ofReal_pos.mpr hZ).ne' ENNReal.ofReal_ne_top

/-- Expectation under the Gibbs law is the normalized weighted integral. -/
theorem gibbs_expect (μ : Measure X) [IsProbabilityMeasure μ] (w : C(X,ℝ)) (hw : ∀ x, 0 < w x)
    (f : C(X,ℝ)) :
    (∫ x, f x ∂(gibbsLaw μ w hw)) = (∫ x, f x * w x ∂μ) / ∫ x, w x ∂μ := by
  rw [gibbsLaw, ProbabilityMeasure.coe_mk, integral_smul_measure, ENNReal.toReal_inv,
    ENNReal.toReal_ofReal (integral_nonneg fun x => (hw x).le),
    integral_withDensity_eq_integral_toReal_smul w.continuous.measurable.ennreal_ofReal
      (ae_of_all μ fun _ => ENNReal.ofReal_lt_top) f,
    smul_eq_mul, div_eq_mul_inv, mul_comm]
  congr 1
  refine integral_congr_ae (ae_of_all μ fun x => ?_)
  simp only [ENNReal.toReal_ofReal (hw x).le, smul_eq_mul, mul_comm]

end Spin
