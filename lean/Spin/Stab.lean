-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Spin.Imports
public import Spin.Model
public import Spin.Linear
public import Spin.Expansion
public import Spin.Integral
public import Spin.Hurwitz
@[expose] public section
noncomputable section
open Filter Topology Finset
namespace Spin

open MeasureTheory

variable {N : ℕ} {V E X ι : Type} [Fintype E] [TopologicalSpace X] [CompactSpace X]
  [MeasurableSpace X] [BorelSpace X] [DecidableEq ι]

private theorem raw_approx_tendsto (G : Graph V E) (s : Spins N V X)
    (μ : Measure X) [IsFiniteMeasure μ] (g : C(X,ℂ)) :
    Tendsto (fun n => raw μ (G.approx s n) g) atTop (𝓝 (raw μ (G.weight s) g)) := by
  -- The sum of the sup norms bounds every bond, even when the edge list is empty.
  refine exp_product_limit μ univ (fun e => G.bond s e) g
    (fun e _ => (G.bond s e).continuous.measurable) g.continuous.measurable
    (∑ e, ‖G.bond s e‖) ‖g‖ (sum_nonneg fun _ _ => norm_nonneg _) (norm_nonneg _)
    ?_ g.norm_coe_le_norm
  intro e he x
  rw [← Real.norm_eq_abs]
  exact ((G.bond s e).norm_coe_le_norm x).trans
    (single_le_sum (f := fun j => ‖G.bond s j‖) (fun _ _ => norm_nonneg _) he)

/-- Nonvanishing for the modified Gibbs factors implies stability of the moment polynomial. -/
theorem stability (G : Graph V E) (s : Spins N V X) (μ : Measure X) [IsProbabilityMeasure μ]
    (L : Finset ι) (f : ι → C(X,ℂ))
    (h : ∀ᶠ n : ℕ in atTop, ∀ z : ι → ℂ, (∀ i ∈ L, 0 < (z i).im) →
      raw μ (G.approx s n) (∏ i ∈ L, (1 + z i • f i)) ≠ 0) :
    ∀ z : ι → ℂ, (∀ i ∈ L, 0 < (z i).im) →
      poly L (fun S => expect μ (G.weight s) (∏ i ∈ S, f i)) z ≠ 0 := by
  -- The fixed limiting partition function rescales every approximant by a nonzero scalar.
  let Z := raw μ (G.weight s) 1
  have hZ : Z ≠ 0 := Complex.ne_zero_of_re_pos (raw_pos μ _ (G.pos s))
  let P (n : ℕ) := Z⁻¹ • raw μ (G.approx s n)
  refine stable_limit L _ (fun n S => P n (∏ i ∈ S, f i)) ?_ ?_ ?_
  · rw [prod_empty, expect_one μ _ (G.pos s)]
    exact one_ne_zero
  · intro S
    exact (tendsto_const_nhds (x := Z⁻¹)).mul (raw_approx_tendsto G s μ (∏ i ∈ S, f i))
  · filter_upwards [h] with n hn
    intro z hz
    unfold poly
    rw [← generating (P n) f L z]
    exact mul_ne_zero (inv_ne_zero hZ) (hn z hz)

end Spin
