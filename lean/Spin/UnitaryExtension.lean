-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Mathlib.Analysis.InnerProductSpace.Basic
public import Mathlib.Analysis.Normed.Operator.Extend
public import Mathlib.LinearAlgebra.Finsupp.LinearCombination

@[expose] public section
noncomputable section
open Filter Topology Finset
namespace Spin

/-- Two total families with the same pairwise inner products are related by a unitary. -/
theorem unitary_extension {A H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (v u : A → H) (hd : Dense ((Submodule.span ℂ (Set.range v)) : Set H))
    (hu : Dense ((Submodule.span ℂ (Set.range u)) : Set H))
    (he : ∀ a b, inner ℂ (u a) (u b) = inner ℂ (v a) (v b)) :
    ∃ U : H ≃ₗᵢ[ℂ] H, ∀ a, U (v a) = u a := by
  let V := Finsupp.linearCombination ℂ v
  let W := Finsupp.linearCombination ℂ u
  rw [← Finsupp.range_linearCombination] at hd hu
  -- Equality of norms on formal sums also identifies the two spaces of null relations.
  have hnorm (c : A →₀ ℂ) : ‖W c‖ = ‖V c‖ := by
    simp only [norm_eq_sqrt_re_inner (𝕜 := ℂ), V, W, Finsupp.linearCombination_apply,
      Finsupp.sum_inner, Finsupp.inner_sum, inner_smul_left, inner_smul_right, he]
  let e := LinearEquiv.refl ℂ (A →₀ ℂ)
  refine ⟨e.extendOfIsometry V W hd hu hnorm, ?_⟩
  intro a
  simpa only [e, V, W, LinearEquiv.refl_apply, Finsupp.linearCombination_single, one_smul]
    using e.extendOfIsometry_eq V W hd hu hnorm (Finsupp.single a 1)

end Spin
