-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Spin.Definitions
public import Spin.Walsh
@[expose] public section
noncomputable section
open Filter Topology Finset
namespace Spin


variable {N : ℕ}

def CovBound (M : Moments N) (o : Fin N) : Prop :=
  ∀ (A B : Word N) (t : ℝ), 0 ≤ t →
    (∀ p ∈ A, ∀ q ∈ B, ‖M [(p.1,o),(q.1,o)]‖ ≤ t) →
      ‖M (A ++ B) - M A * M B‖ ≤ budget (A.length + B.length) * t

def TimeBound (M : Moments N) (o : Fin N) (r : ℝ) : Prop :=
  ∀ (p q : Site) (h : ℕ), p.1 + h = q.1 → ‖M [(p,o),(q,o)]‖ ≤ r ^ h

def SpaceBound (M : Moments N) (o : Fin N) (r : ℝ) : Prop :=
  ∀ (p q : Site) (h : ℕ), p.2 + h = q.2 → ‖M [(p,o),(q,o)]‖ ≤ r ^ h

def pairWord (R : ℕ) (i : Fin N) : Future N :=
  [((0,0),i),((0,R),i)]

def pairCov (M : Moments N) (R h : ℕ) : ℂ :=
  ∑ i : Fin N, ∑ j : Fin N,
    (M (reflect (pairWord R i) ++ advance h (pairWord R j)) -
      M (reflect (pairWord R i)) * M (advance h (pairWord R j)))

end Spin
