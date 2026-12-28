-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Spin.Definitions
public import Spin.Torus
public import Spin.Transfer
public import Spin.Density
public import Spin.Free
@[expose] public section
noncomputable section
open Filter Topology Finset
namespace Spin

variable {N : ℕ} {M : Moments N} {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

theorem Completion.words {P : Transfer M H} (C : Completion P) :
    Dense ((Submodule.span ℂ (Set.range P.v)) : Set H) := by
  simpa only [C.project] using dense_words C.c C.real_coord C.separates C.Q C.dense

/-- Free-square data at the same temperature as the plane state. A indexes
continuous local tests, D indexes finite conditional regions, and K is the
compact space of laws. The observed dot product is a sum over all coordinates. -/
structure FreePresentation (M : Moments N) where
  K : Type
  A : Type
  D : Type
  [top : TopologicalSpace K]
  [compact : CompactSpace K]
  F : FreeBoxes K A D
  μ : K
  gibbs : StationaryGibbs F μ
  dot_spec : ∀ h : ℕ, F.test (F.dot h) μ =
    ∑ i : Fin N, (M [((0,0),i),((h,0),i)]).re

attribute [instance] FreePresentation.top FreePresentation.compact

/-- Three components use Barez's stationary uniqueness and the finite
free-square estimate of ClassicalON, Theorem 1.1. -/
def ThreeInputs (M : Moments N) : Prop :=
  ∃ W : FreePresentation M, Barez W.F ∧ ClassicalON W.F

end Spin
