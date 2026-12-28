-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Spin.SphereModel
public import Spin.Spherical
@[expose] public section
noncomputable section
open Filter Topology Finset
namespace Spin

open MeasureTheory

private theorem ortho_transpose_mul {N : ℕ} (g : SpinMatrix N) (hg : Orthogonal g) :
    g.transpose * g = 1 := by
  apply Matrix.ext
  intro j k
  simpa only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.one_apply] using hg j k

/-- For a square matrix, orthonormal columns give orthonormal rows. -/
theorem ortho_rows {N : ℕ} (g : SpinMatrix N) (hg : Orthogonal g) (j k : Fin N) :
    ∑ i, g j i * g k i = if j = k then 1 else 0 := by
  have h : g * g.transpose = 1 := mul_eq_one_comm.mp (ortho_transpose_mul g hg)
  simpa only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.one_apply] using
    congrArg (fun A : SpinMatrix N => A j k) h

theorem ortho_dot {N : ℕ} (g : SpinMatrix N) (hg : Orthogonal g) (x y : Fin N → ℝ) :
    dotProduct (g.mulVec x) (g.mulVec y) = dotProduct x y := by
  rw [Matrix.dotProduct_mulVec, Matrix.vecMul_mulVec, ortho_transpose_mul g hg, Matrix.vecMul_one]

def orthoIsometry {N : ℕ} (g : SpinMatrix N) (hg : Orthogonal g) :
    EuclideanSpace ℝ (Fin N) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin N) := by
  refine ((Matrix.toEuclideanLin g).isometryOfInner ?_).toLinearIsometryEquiv rfl
  intro x y
  simp only [EuclideanSpace.inner_eq_star_dotProduct, star_trivial]
  exact ortho_dot g hg y.ofLp x.ofLp

/-- A simultaneous orthogonal change of all spins acts by the rows of the
matrix on coordinates and preserves the finite graph Gibbs expectation. -/
theorem ortho_change {N : ℕ} [NeZero N] {V E : Type} [Fintype V] [Fintype E]
    (G : Graph V E) (g : SpinMatrix N) (hg : Orthogonal g) :
    let s := sphereSites N V
    let L := expect (productLaw V (sphereLaw N)) (G.weight s)
    ∃ F : C(V → UnitSpin N, V → UnitSpin N),
      (∀ v i x, s.comp v i (F x) = ∑ j, (g i j : ℂ) * s.comp v j x) ∧
      ∀ f : C(V → UnitSpin N, ℂ), L (f.comp F) = L f := by
  intro s L
  let e := orthoIsometry g hg
  have hc : Continuous (sphereAction e) :=
    (e.continuous.comp continuous_subtypeVal).subtype_mk _
  let F : C(V → UnitSpin N, V → UnitSpin N) :=
    ⟨fun x v => sphereAction e (x v), continuous_pi fun v => hc.comp (continuous_apply v)⟩
  refine ⟨F, ?_, ?_⟩
  · intro v i x
    change ((∑ j, g i j * (x v).val j : ℝ) : ℂ) =
      ∑ j, (g i j : ℂ) * ((x v).val j : ℂ)
    simp only [Complex.ofReal_sum, Complex.ofReal_mul]
  -- The same matrix acts at both ends of each edge.
  have hw (x : V → UnitSpin N) : G.weight s (F x) = G.weight s x := by
    change Real.exp _ = Real.exp _
    congr 1
    refine sum_congr rfl fun a _ => ?_
    simp only [Graph.bond, Spins.dot, smul_apply, smul_eq_mul, sum_apply, mul_apply]
    congr 1
    exact ortho_dot g hg (x (G.src a)).val.ofLp (x (G.dst a)).val.ofLp
  let μ := productLaw V (sphereLaw N)
  have hF : μ.map F = μ := by
    simpa only [(sphereLaw_preserving e).map_eq] using!
      Measure.pi_map_pi (μ := fun _ : V => sphereLaw N) (f := fun _ => sphereAction e)
        (fun _ => (sphereLaw_preserving e).aemeasurable)
  intro f
  have hraw : raw μ (G.weight s) (f.comp F) = raw μ (G.weight s) f := by
    have ht : Continuous (fun x => (G.weight s x : ℂ) * f x) := by fun_prop
    have h := integral_map_of_stronglyMeasurable (μ := μ) F.continuous.measurable
      ht.stronglyMeasurable
    rw [hF] at h
    change (∫ x, (G.weight s x : ℂ) * f (F x) ∂μ) = ∫ x, (G.weight s x : ℂ) * f x ∂μ
    simpa only [hw] using h.symm
  exact congrArg ((raw μ (G.weight s) 1)⁻¹ • ·) hraw

end Spin
