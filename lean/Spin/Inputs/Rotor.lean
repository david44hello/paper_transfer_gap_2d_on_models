-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Spin.Definitions
public import Spin.Model
public import Spin.Linear
public import Spin.Pair
@[expose] public section
noncomputable section
open Filter Topology Finset
namespace Spin
open MeasureTheory
variable {N : ℕ} {V E X ι : Type} [Fintype E]
  [TopologicalSpace X] [CompactSpace X] [MeasurableSpace X] [BorelSpace X]
  [DecidableEq ι]

theorem small_couplings (G : Graph V E) :
    ∀ᶠ n : ℕ in atTop, 0 < n ∧ ∀ e, 0 ≤ G.coupling e / n ∧ G.coupling e / n ≤ 1 := by
  filter_upwards [eventually_gt_atTop (0 : ℕ),
    tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop (∑ e, G.coupling e))] with n hn h
  refine ⟨hn, fun e => ⟨div_nonneg (G.ferro e) (Nat.cast_nonneg _), ?_⟩⟩
  exact (div_le_one (by exact_mod_cast hn : 0 < (n : ℝ))).2
    ((single_le_sum (f := G.coupling) (fun j _ => G.ferro j) (mem_univ e)).trans h)

end Spin
