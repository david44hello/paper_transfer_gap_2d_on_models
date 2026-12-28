-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Spin.Definitions
@[expose] public section
noncomputable section
open Filter Topology Finset
namespace Spin

open scoped ComplexConjugate
variable {N : ℕ}

def forward (w : Future N) : Future N :=
  w.map fun p => ((p.1.1+1,p.1.2),p.2)

def ReflectionPositive (M : Moments N) (n : ℕ) : Prop :=
  ∀ (I : Type) [Fintype I] (w : I → Future N) (c : I → ℂ),
    0 ≤ (∑ i, ∑ j, (conj (c i) * c j) * M (reflect (w i) ++ advance n (w j))).re

/-- Word classes in the completion of the site-reflection form. -/
structure WordSpace (M : Moments N) (H : Type) [NormedAddCommGroup H] [InnerProductSpace ℂ H] where
  v : Future N → H
  gram : ∀ w z, inner ℂ (v w) (v z) = M (reflect w ++ advance 0 z)
  dense : Dense ((Submodule.span ℂ (Set.range v)) : Set H)

end Spin
