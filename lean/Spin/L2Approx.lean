-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Mathlib.MeasureTheory.Function.ContinuousMapDense
public import Mathlib.MeasureTheory.Function.L2Space
public import Mathlib.Topology.Metrizable.Urysohn

@[expose] public section
noncomputable section
open Filter Topology Finset
namespace Spin

open MeasureTheory TopologicalSpace

/-- A uniformly dense family of continuous functions approximates bounded measurable
functions in mean square for any finite Borel measure. -/
theorem approximate_dense {X : Type} [TopologicalSpace X] [CompactSpace X] [T2Space X]
    [SecondCountableTopology X] [MeasurableSpace X] [BorelSpace X]
    (μ : Measure X) [IsFiniteMeasure μ] (S : Set C(X,ℂ)) (hd : Dense S)
    (f : X → ℂ) (hm : Measurable f) (hb : ∃ B : ℝ, ∀ x, ‖f x‖ ≤ B)
    (ε : ℝ) (he : 0 < ε) :
    ∃ g ∈ S, (∫ x, ‖f x - g x‖ ^ 2 ∂μ) < ε := by
  obtain ⟨B, hB⟩ := hb
  have hf : MemLp f 2 μ := MemLp.of_bound hm.aestronglyMeasurable B (ae_of_all μ hB)
  let T : C(X, ℂ) →L[ℝ] Lp ℂ 2 μ := ContinuousMap.toLp 2 μ ℝ
  have hT : DenseRange T := ContinuousMap.toLp_denseRange ℂ μ ℝ ENNReal.ofNat_ne_top
  -- Spend half the L² tolerance on each of the two approximations.
  have hr := half_pos (Real.sqrt_pos.2 he)
  obtain ⟨u, hu⟩ := hT.exists_dist_lt (hf.toLp f) hr
  obtain ⟨δ, hδ, hcont⟩ := Metric.continuousAt_iff.mp (T.continuous.continuousAt (x := u)) _ hr
  obtain ⟨g, hg, hug⟩ := hd.exists_dist_lt u hδ
  have hdist : dist (hf.toLp f) (T g) < Real.sqrt ε := by
    rw [dist_comm] at hug
    exact (dist_triangle_right _ _ (T u)).trans_lt
      ((add_lt_add hu (hcont hug)).trans_eq (add_halves _))
  refine ⟨g, hg, ?_⟩
  rw [dist_eq_norm] at hdist
  have hae : ⇑(hf.toLp f - T g) =ᵐ[μ] f - ⇑g :=
    (Lp.coeFn_sub _ _).trans (hf.coeFn_toLp.sub (ContinuousMap.coeFn_toLp μ g))
  calc
    (∫ x, ‖f x - g x‖ ^ 2 ∂μ) = ‖hf.toLp f - T g‖ ^ 2 := by
      rw [← real_inner_self_eq_norm_sq, L2.inner_def]
      refine integral_congr_ae ?_
      filter_upwards [hae] with x hx
      rw [real_inner_self_eq_norm_sq, hx, Pi.sub_apply]
    _ < ε := (Real.lt_sqrt (norm_nonneg _)).mp hdist

end Spin
