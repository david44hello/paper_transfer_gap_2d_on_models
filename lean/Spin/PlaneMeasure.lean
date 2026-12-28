-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Spin.GibbsLaw
public import Spin.SphereModel
@[expose] public section
noncomputable section
open Filter Topology Finset
namespace Spin

open MeasureTheory

-- The complex normalization in finiteMom agrees with the probability law.
private theorem expect_eq_gibbs {X : Type} [TopologicalSpace X] [CompactSpace X]
    [MeasurableSpace X] [BorelSpace X] (μ : Measure X) [IsProbabilityMeasure μ]
    (w : C(X,ℝ)) (hw : ∀ x, 0 < w x) (f : C(X,ℂ)) :
    expect μ w f = ∫ x, f x ∂(gibbsLaw μ w hw) := by
  change (∫ x, (w x : ℂ) * 1 ∂μ)⁻¹ * (∫ x, (w x : ℂ) * f x ∂μ) = _
  rw [gibbsLaw, ProbabilityMeasure.coe_mk, integral_smul_measure, ENNReal.toReal_inv,
    ENNReal.toReal_ofReal (integral_nonneg fun x => (hw x).le),
    integral_withDensity_eq_integral_toReal_smul w.continuous.measurable.ennreal_ofReal
      (ae_of_all μ fun _ => ENNReal.ofReal_lt_top) f]
  have hreal (x : X) := ENNReal.toReal_ofReal (hw x).le
  simp only [mul_one, integral_complex_ofReal, hreal, Complex.real_smul, Complex.ofReal_inv]

variable {N : ℕ}

private theorem continuous_word (w : Word N) :
    Continuous (fun x : Config N => (w.map fun p => (sphereCoord N p.2 (x p.1) : ℂ)).prod) :=
  continuous_list_prod (f := fun (p : Slot N) (x : Config N) => (sphereCoord N p.2 (x p.1) : ℂ))
    w fun _ _ => by fun_prop

-- Extend each torus configuration periodically to the whole plane.
private theorem wrapped_moments [NeZero N] {β : ℝ} (hβ : 0 < β) (k : ℕ) :
    ∃ μ : ProbabilityMeasure (Config N), HasMoments μ
      (finiteMom (torus k β hβ) (sphereSites N (Vertex k))
        (productLaw (Vertex k) (sphereLaw N)) (wrap k)) := by
  let G := torus k β hβ
  let s := sphereSites N (Vertex k)
  let ρ := productLaw (Vertex k) (sphereLaw N)
  let τ : C(Vertex k → UnitSpin N, Config N) :=
    ⟨fun x p => x (wrap k p), continuous_pi fun p => continuous_apply (wrap k p)⟩
  refine ⟨(gibbsLaw ρ (G.weight s) (G.pos s)).map τ, fun w => ?_⟩
  rw [finiteMom, expect_eq_gibbs ρ (G.weight s) (G.pos s), ProbabilityMeasure.toMeasure_map,
    integral_map τ.continuous.measurable.aemeasurable (continuous_word w).aestronglyMeasurable]
  refine integral_congr_ae (Eventually.of_forall fun x => ?_)
  induction w with
  | nil => rfl
  | cons p w ih =>
    exact congrArg (fun z : ℂ => (sphereCoord N p.2 (x (wrap k p.1)) : ℂ) * z) ih

/-- A single weak limit of the periodic laws realizes all cylinder moments. -/
theorem plane_measure {N : ℕ} [NeZero N] {M : Moments N} {β : ℝ} (hβ : 0 < β)
    (L : SquareLimit M hβ) : ∃ μ : ProbabilityMeasure (Config N), HasMoments μ M := by
  obtain ⟨size, _, hl⟩ := L
  choose μ hμ using fun n => wrapped_moments (N := N) hβ (size n)
  obtain ⟨ν, hν⟩ := exists_clusterPt_of_compactSpace (Filter.map μ atTop)
  obtain ⟨U, hU, hlim⟩ := mapClusterPt_iff_ultrafilter.mp
    (show MapClusterPt ν atTop μ from hν)
  refine ⟨ν, fun w => ?_⟩
  exact tendsto_nhds_unique_of_eventuallyEq ((hl w).mono_left hU)
    (ProbabilityMeasure.tendsto_integral_of_continuous_of_compactSpace (continuous_word w) hlim)
    (Eventually.of_forall fun n => hμ n w)

end Spin
