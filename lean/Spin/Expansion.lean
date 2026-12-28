-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Spin.Imports
@[expose] public section
noncomputable section
open Filter Topology Finset
namespace Spin

variable {X ι : Type} [TopologicalSpace X] [DecidableEq ι]

theorem generating (E : C(X,ℂ) →ₗ[ℂ] ℂ) (C₀ : ι → C(X,ℂ)) (L : Finset ι) (z : ι → ℂ) :
    E (∏ i ∈ L, (1 + z i • C₀ i)) =
      ∑ S ∈ L.powerset, E (∏ i ∈ S, C₀ i) * ∏ i ∈ S, z i := by
  have h (S : Finset ι) :
      (∏ i ∈ S, z i • C₀ i) = (∏ i ∈ S, z i) • (∏ i ∈ S, C₀ i) := by
    induction S using Finset.induction_on with
    | empty => simp
    | @insert i S hi ih =>
      rw [Finset.prod_insert hi, Finset.prod_insert hi, Finset.prod_insert hi, ih]
      apply ContinuousMap.ext
      intro x
      simp only [mul_apply, smul_apply, smul_eq_mul]
      ring
  rw [Finset.prod_one_add, map_sum]
  refine Finset.sum_congr rfl ?_
  intro S _
  rw [h S, map_smul, smul_eq_mul, mul_comm]

end Spin
