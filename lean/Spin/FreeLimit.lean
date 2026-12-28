-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Spin.Imports
public import Spin.Free
public import Spin.Boundary
@[expose] public section
noncomputable section
open Filter Topology Finset
namespace Spin

/-- Pass the free-square estimate to the unique stationary Gibbs state. -/
theorem free_limit {K A D : Type} [TopologicalSpace K] [CompactSpace K] (F : FreeBoxes K A D)
    (μ : K) (hs : StationaryGibbs F μ) (hb : Barez F) (hc : ClassicalON F) :
    ∃ C q : ℝ, 0 < C ∧ 0 < q ∧ q < 1 ∧ ∀ h, F.test (F.dot h) μ ≤ C * q ^ h := by
  -- Use one filter for all tests, without any countability condition on K.
  obtain ⟨ν, hν⟩ := exists_clusterPt_of_compactSpace (Filter.map F.average atTop)
  obtain ⟨U, hU, havg⟩ := mapClusterPt_iff_ultrafilter.mp
    (show MapClusterPt ν atTop F.average from hν)
  have hpos : ∀ᶠ n : ℕ in (U : Filter ℕ), 0 < n :=
    (eventually_gt_atTop 0).filter_mono hU
  have hmean (a : A) :
      Tendsto (fun n => squareMean n (fun p => F.test a (F.free n p)))
        (U : Filter ℕ) (𝓝 (F.test a ν)) := by
    refine (((F.test a).continuous.tendsto ν).comp havg).congr' ?_
    exact hpos.mono fun n hn => F.mean_spec n hn a
  have hbound (g : C(K, ℝ)) (n : ℕ) (p : Site) : |g (F.free n p)| ≤ ‖g‖ := by
    simpa only [Real.norm_eq_abs] using g.norm_coe_le_norm (F.free n p)
  have hstat : StationaryGibbs F ν := by
    constructor
    · intro u a
      apply sub_eq_zero.mp
      refine tendsto_nhds_unique ((hmean (F.shift u a)).sub (hmean a)) ?_
      simp only [F.shift_spec]
      exact (square_shift (fun n p => F.test a (F.free n p)) _ (norm_nonneg _)
        (hbound (F.test a)) u).mono_left hU
    · intro d a
      obtain ⟨k, hk⟩ := F.interior d a
      let g := F.test (F.conditional d a) - F.test a
      have herr := square_error (fun n p => g (F.free n p)) ‖g‖ (norm_nonneg _) (hbound g) k
        (fun n p hp => sub_eq_zero.mpr (hk n p hp))
      apply sub_eq_zero.mp
      refine tendsto_nhds_unique ((hmean (F.conditional d a)).sub (hmean a)) ?_
      simpa only [g, sub_apply, squareMean, sum_sub_distrib, sub_div]
        using herr.mono_left hU
  rw [hb μ ν hs hstat]
  obtain ⟨C, q, hC, hq, hq1, hdecay⟩ := hc
  refine ⟨C, q, hC, hq, hq1, ?_⟩
  intro h
  obtain ⟨e, he, hle⟩ := square_upper (fun n p => F.test (F.dot h) (F.free n p))
    _ (norm_nonneg _) (hbound (F.test (F.dot h))) h (C * q ^ h) (fun n => hdecay n h)
  have hup : Tendsto (fun n => C * q ^ h + e n) (U : Filter ℕ) (𝓝 (C * q ^ h)) := by
    simpa only [add_zero] using (he.mono_left hU).const_add (C * q ^ h)
  exact le_of_tendsto_of_tendsto (hmean (F.dot h)) hup (hpos.mono hle)

end Spin
