-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Spin.Imports
@[expose] public section
noncomputable section
open Filter Topology Finset
namespace Spin

open scoped Pointwise in
/-- Products of real coordinates that separate points span a dense subspace after
passing through a continuous linear map with dense range. The empty word gives the unit. -/
theorem dense_words {Y H A : Type} [TopologicalSpace Y] [CompactSpace Y] [T2Space Y]
    [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (c : A → C(Y,ℂ)) (hr : ∀ i y, (c i y).im = 0)
    (hs : ∀ y z : Y, y ≠ z → ∃ i, c i y ≠ c i z)
    (Q : C(Y,ℂ) →L[ℂ] H) (hd : DenseRange Q) :
    Dense ((Submodule.span ℂ (Set.range (fun w : List A => Q ((w.map c).prod)))) : Set H) := by
  let B := StarAlgebra.adjoin ℂ (Set.range c)
  have hsep : B.SeparatesPoints := by
    intro y z hyz
    obtain ⟨i, hi⟩ := hs y z hyz
    exact ⟨c i, ⟨c i, StarAlgebra.subset_adjoin ℂ (Set.range c) ⟨i, rfl⟩, rfl⟩, hi⟩
  have hB : Dense (B : Set C(Y,ℂ)) := by
    rw [dense_iff_closure_eq, ← StarSubalgebra.topologicalClosure_coe,
      ContinuousMap.starSubalgebra_topologicalClosure_eq_top_of_separatesPoints B hsep]
    rfl
  -- Conjugation adds no generators, so every multiplicative generator is a word.
  have hc (i : A) : star (c i) = c i := by
    ext1 y
    exact Complex.conj_eq_iff_im.mpr (hr i y)
  have hstar : star (Set.range c) = Set.range c := by
    rw [← Set.image_star, ← Set.range_comp]
    simp only [Function.comp_def, hc]
  refine (hd.dense_image Q.continuous hB).mono ?_
  change Q.toLinearMap '' (B.toSubalgebra.toSubmodule : Set C(Y,ℂ)) ⊆ _
  unfold B
  rw [StarAlgebra.adjoin_eq_span, hstar, Set.union_self, ← FreeMonoid.mrange_lift]
  apply (Submodule.image_span_subset Q.toLinearMap _ _).mpr
  rintro _ ⟨w, rfl⟩
  rw [FreeMonoid.lift_apply]
  exact Submodule.subset_span ⟨w.toList, rfl⟩

end Spin
