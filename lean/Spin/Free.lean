-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Spin.Definitions
public import Spin.Plane
@[expose] public section
noncomputable section
open Filter Topology Finset
namespace Spin


def squareMean (n : ℕ) (f : Site → ℝ) : ℝ :=
  (∑ p ∈ square n 0, f p) / (n : ℝ)^2

/-- Local tests on a compact space of probability states. The continuous functions
on the state space record expectation of each test. The identities for a free
square apply whenever the translated support and its neighbors are inside. -/
structure FreeBoxes (K A D : Type) [TopologicalSpace K] where
  test : A → C(K,ℝ)
  shift : Site → A → A
  conditional : D → A → A
  dot : ℕ → A
  free : ℕ → Site → K
  average : ℕ → K
  mean_spec : ∀ n : ℕ, 0 < n → ∀ a, test a (average n) =
      squareMean n (fun p => test a (free n p))
  shift_spec : ∀ n p u a, test (shift u a) (free n p) = test a (free n (p + u))
  interior : ∀ d a, ∃ k, ∀ n p, p ∈ square n k →
    test (conditional d a) (free n p) = test a (free n p)

variable {K A D : Type} [TopologicalSpace K]

/-- Stationarity and the Gibbs identities on all local tests. -/
def StationaryGibbs (F : FreeBoxes K A D) (μ : K) : Prop :=
  (∀ u a, F.test (F.shift u a) μ = F.test a μ) ∧
  (∀ d a, F.test (F.conditional d a) μ = F.test a μ)

/-- Barez, Theorems 1 and 2, in dimension two. -/
def Barez (F : FreeBoxes K A D) : Prop :=
  ∀ μ ν, StationaryGibbs F μ → StationaryGibbs F ν → μ = ν

/-- ClassicalON, Theorem 1.1, along one axis with both sites in a free square. -/
def ClassicalON (F : FreeBoxes K A D) : Prop :=
  ∃ C q : ℝ, 0 < C ∧ 0 < q ∧ q < 1 ∧ ∀ n h : ℕ, ∀ p ∈ square n h,
    F.test (F.dot h) (F.free n p) ≤ C * q ^ h

end Spin
