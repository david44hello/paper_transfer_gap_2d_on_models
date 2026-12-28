-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Spin.Definitions
public import Spin.Imports
@[expose] public section
noncomputable section
open Filter Topology Finset
namespace Spin

open MeasureTheory
variable {V Y : Type} [MeasurableSpace Y]

/-- Exchanging the spins on `d` preserves the law of two independent configurations. -/
theorem exchange_preserving [DecidableEq V] (d : Finset V)
    (ν : Measure Y) [IsProbabilityMeasure ν] :
    let μ := Measure.infinitePi (fun _ : V => ν)
    MeasurePreserving (fun z : (V → Y) × (V → Y) => (mix d z.1 z.2, mix d z.2 z.1))
      (μ.prod μ) (μ.prod μ) := by
  intro μ
  -- Pair the two spins at each site so the exchange acts coordinatewise.
  let pair := (MeasurableEquiv.arrowProdEquivProdArrow Y Y V).symm
  let ρ := Measure.infinitePi (fun _ : V => ν.prod ν)
  have hpair : MeasurePreserving pair (μ.prod μ) ρ :=
    ⟨pair.measurable, Measure.infinitePi_prod_infinitePi (fun _ : V => ν)
      (ν := fun _ : V => ν)⟩
  let swapAt (i : V) (p : Y × Y) :=
    (if i ∈ d then p.2 else p.1, if i ∈ d then p.1 else p.2)
  have hsite (i : V) : MeasurePreserving (swapAt i) (ν.prod ν) (ν.prod ν) := by
    by_cases hi : i ∈ d
    · simp only [swapAt, ite_eq_left hi]
      exact Measure.measurePreserving_swap
    · simp only [swapAt, ite_eq_right hi]
      exact MeasurePreserving.id _
  have hswap : MeasurePreserving (fun x : V → Y × Y => fun i => swapAt i (x i)) ρ ρ := by
    refine ⟨.of_eval fun i => (hsite i).measurable.comp (measurable_pi_apply i), ?_⟩
    exact (Measure.infinitePi_map_pi (fun _ : V => ν.prod ν) (f := swapAt)
      (fun i => (hsite i).measurable)).trans
        (congrArg Measure.infinitePi (funext fun i => (hsite i).map_eq))
  exact (MeasurePreserving.symm pair hpair).comp (hswap.comp hpair)

/-- A permutation of the sites preserves the common product law. -/
theorem reindex_preserving (σ : Equiv.Perm V) (ν : Measure Y) [IsProbabilityMeasure ν] :
    let μ := Measure.infinitePi (fun _ : V => ν)
    MeasurePreserving (fun x : V → Y => fun i => x (σ i)) μ μ := by
  intro μ
  let e := MeasurableEquiv.piCongrLeft (fun _ : V => Y) σ
  have he : MeasurePreserving e μ μ :=
    ⟨e.measurable, Measure.infinitePi_map_piCongrLeft (fun _ : V => ν) σ⟩
  exact MeasurePreserving.symm e he

end Spin
