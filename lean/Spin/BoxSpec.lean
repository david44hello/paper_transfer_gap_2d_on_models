-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Spin.Imports
public import Spin.Resampling
public import Spin.Lattice
public import Spin.GibbsLaw
@[expose] public section
noncomputable section
open Filter Topology Finset
namespace Spin

open MeasureTheory

variable {Y : Type} [TopologicalSpace Y] [CompactSpace Y] [T2Space Y]
    [SecondCountableTopology Y] [MeasurableSpace Y] [BorelSpace Y]

/-- Resampling on `d` preserves the free-square law viewed from `p` whenever
all bonds incident to the translated region lie inside the square. -/
theorem box_condition (ν : Measure Y) [IsProbabilityMeasure ν] (A : C(Y × Y,ℝ))
    (n : ℕ) (p : Site) (d : Finset Site) (f g : C(Site → Y,ℝ))
    (hp : ∀ z ∈ neighborhood d, p + z ∈ square n 0)
    (hg : ∀ x, g x * (∫ y, localWeight A d (mix d x y) ∂Measure.infinitePi (fun _ : Site => ν)) =
      ∫ y, f (mix d x y) * localWeight A d (mix d x y) ∂Measure.infinitePi (fun _ : Site => ν)) :
    let μ := Measure.infinitePi (fun _ : Site => ν)
    let B := gibbsLaw μ (freeWeight A n) (freeWeight_pos A n)
    (∫ x, g (translateConfig p x) ∂B) = ∫ x, f (translateConfig p x) ∂B := by
  intro μ B
  let W := (freeWeight A n).comp (translateConfig (-p))
  have ht : MeasurePreserving (translateConfig p) μ μ :=
    reindex_preserving (Equiv.addLeft p) ν
  have hinv (x : Site → Y) : translateConfig (-p) (translateConfig p x) = x := by
    funext i
    simp
  -- Move the translation from the observable to the weight in each numerator.
  have shift (u : C(Site → Y,ℝ)) :
      (∫ x, u (translateConfig p x) ∂B) =
        (∫ x, u x * W x ∂μ) / ∫ x, freeWeight A n x ∂μ := by
    refine (gibbs_expect μ (freeWeight A n) (freeWeight_pos A n)
      (u.comp (translateConfig p))).trans ?_
    apply congrArg (fun r : ℝ => r / ∫ x, freeWeight A n x ∂μ)
    have he := integral_map_of_stronglyMeasurable (μ := μ) ht.measurable
      (u * W).continuous.stronglyMeasurable
    rw [ht.map_eq] at he
    refine Eq.trans ?_ he.symm
    refine integral_congr_ae (Eventually.of_forall fun x => ?_)
    simp only [mul_apply, ContinuousMap.comp_apply, W, hinv]
  rw [shift g, shift f]
  exact congrArg (fun r : ℝ => r / ∫ x, freeWeight A n x ∂μ)
    (resampling_integral d ν (localWeight A d) W f g (localWeight_pos A d)
      (weight_ratio A d n p hp) hg)

end Spin
