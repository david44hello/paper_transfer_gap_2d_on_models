-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Spin.Definitions
public import Spin.Imports
public import Spin.Reference
@[expose] public section
noncomputable section
open Filter Topology Finset
namespace Spin

open MeasureTheory

theorem unitSpin_compact (N : ℕ) : CompactSpace (UnitSpin N) := inferInstance

theorem sphereCoord_apply (N : ℕ) (i : Fin N) (y : UnitSpin N) :
    sphereCoord N i y = y.val i := rfl

theorem sphereCoord_unit (N : ℕ) (y : UnitSpin N) :
    ∑ i, sphereCoord N i y ^ 2 = 1 := by
  change ∑ i, y.val i ^ 2 = 1
  rw [← EuclideanSpace.real_norm_sq_eq, norm_eq_of_mem_sphere y, one_pow]

variable {N : ℕ}

theorem sphereLaw_isProbability (hN : 2 ≤ N) : IsProbabilityMeasure (sphereLaw N) := by
  have hdim : NeZero N := ⟨by omega⟩
  have hmass : NeZero (sphereSurface N) := ⟨Measure.toSphere_ne_zero _⟩
  unfold sphereLaw
  infer_instance

section Orthogonal

variable (e : EuclideanSpace ℝ (Fin N) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin N))

/-- Restrict an orthogonal transformation to the unit sphere. -/
def sphereAction (y : UnitSpin N) : UnitSpin N :=
  ⟨e y.val, mem_sphere_zero_iff_norm.mpr ((e.norm_map _).trans (norm_eq_of_mem_sphere y))⟩

open scoped Pointwise in
/-- Taking the cone over a set of directions commutes with orthogonal preimages. -/
private theorem sphere_preimage_cone (s : Set (UnitSpin N)) :
    Set.Ioo (0 : ℝ) 1 • (Subtype.val '' (sphereAction e ⁻¹' s)) =
      e ⁻¹' (Set.Ioo (0 : ℝ) 1 • (Subtype.val '' s)) := by
  ext x
  constructor
  · rintro ⟨r, hr, _, ⟨y, hy, rfl⟩, rfl⟩
    exact ⟨r, hr, _, ⟨sphereAction e y, hy, rfl⟩, (map_smul e r y.val).symm⟩
  · rintro ⟨r, hr, _, ⟨y, hy, rfl⟩, hx⟩
    refine ⟨r, hr, _, ⟨sphereAction e.symm y, ?_, rfl⟩, ?_⟩
    · change sphereAction e (sphereAction e.symm y) ∈ s
      rwa [show sphereAction e (sphereAction e.symm y) = y from
        Subtype.ext (e.apply_symm_apply y.val)]
    · apply e.injective
      change e (r • e.symm y.val) = e x
      rwa [map_smul, e.apply_symm_apply]

/-- Orthogonal maps preserve the uniform law since they preserve volumes of cones. -/
theorem sphereLaw_preserving :
    MeasurePreserving (sphereAction e) (sphereLaw N) (sphereLaw N) := by
  have hm : Measurable (sphereAction e) :=
    (e.continuous.measurable.comp measurable_subtypeVal).subtype_mk
  unfold sphereLaw
  apply MeasurePreserving.smul_measure
  refine ⟨hm, ?_⟩
  ext s hs
  rw [Measure.map_apply hm hs, Measure.toSphere_apply' _ (hm hs),
    Measure.toSphere_apply' _ hs, sphere_preimage_cone,
    e.measurePreserving.measure_preimage_emb e.toMeasurableEquiv.measurableEmbedding]

end Orthogonal

private theorem exists_spin_sign {a : ℝ} (ha : a ^ 2 = 1) :
    ∃ d : ℝ ≃ₗᵢ[ℝ] ℝ, ∀ x, d x = a * x := by
  rcases sq_eq_one_iff.mp ha with rfl | rfl
  · exact ⟨.refl ℝ ℝ, fun x => (one_mul x).symm⟩
  · exact ⟨.neg ℝ, fun x => (neg_one_mul x).symm⟩

/-- Signed permutations of the coordinates preserve the single-spin distribution. -/
theorem sphere_siteSymmetry (_hN : 2 ≤ N) : SiteSymmetry (sphereCoord N) (sphereLaw N) := by
  intro σ ε hε
  choose d hd using fun i => exists_spin_sign (hε i)
  -- Reindexing by σ.symm reads the input coordinate σ i at output i.
  let e := (LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ σ.symm).trans
    (LinearIsometryEquiv.piLpCongrRight 2 d)
  exact ⟨sphereAction e, sphereLaw_preserving e, fun i y => hd i (y.val (σ i))⟩

end Spin
