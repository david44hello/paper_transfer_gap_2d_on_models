-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Spin.Definitions
public import Spin.Lists
public import Spin.SignLift
@[expose] public section
noncomputable section
open Filter Topology Finset
namespace Spin

open MeasureTheory
variable {N : ℕ}

/-- Reference coordinates on a periodic square. The symmetries below are
properties of the independent uniform single-site reference law. -/
structure Box (N k : ℕ) (o : Fin N) where
  X : Type
  [top : TopologicalSpace X]
  [compact : CompactSpace X]
  [meas : MeasurableSpace X]
  [borel : BorelSpace X]
  spins : Spins N (Vertex k) X
  μ : Measure X
  [prob : IsProbabilityMeasure μ]
  signed : SignedSymmetry spins μ
  localSigns : LocalSigns spins μ o
  permute : ∀ σ : Equiv.Perm (Vertex k), ∃ F : X → X,
    (∀ p i x, spins.coord p i (F x) = spins.coord (σ p) i x) ∧
    ∀ f : C(X,ℂ), (∫ x, f (F x) ∂μ) = ∫ x, f x ∂μ

attribute [instance] Box.top Box.compact Box.meas Box.borel Box.prob

variable {k : ℕ} {o : Fin N} {β : ℝ}

def Box.mom (B : Box N k o) (hβ : 0 < β) : Moments N :=
  finiteMom (torus k β hβ) B.spins B.μ (wrap k)

def Box.rotor (B : Box N k o) (hβ : 0 < β) : Prop :=
  ∀ ι : Type, DAmbrosio ι (torus k β hβ) B.spins B.μ o

/-- Local convergence, tested against every coordinate monomial, along a
subsequence of even square tori with side tending to infinity. -/
structure Periodic (M : Moments N) (o : Fin N) (hβ : 0 < β) where
  size : ℕ → ℕ
  grows : Tendsto size atTop atTop
  box : ∀ n, Box N (size n) o
  limit : ∀ A, Tendsto (fun n => (box n).mom hβ A) atTop (𝓝 (M A))

def Periodic.rotor {M : Moments N} {hβ : 0 < β} (P : Periodic M o hβ) : Prop :=
  ∀ n, (P.box n).rotor hβ

theorem periodic_cov {M : Moments N} {hβ : 0 < β} (P : Periodic M o hβ)
    (hN : 2 ≤ N) (hd : P.rotor) : CovBound M o :=
  cov_limit (fun n => (P.box n).mom hβ) M o P.limit fun n =>
    finite_cov _ _ _ _ o hN (P.box n).signed (hd n)

end Spin
