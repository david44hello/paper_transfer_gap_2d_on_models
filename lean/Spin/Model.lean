-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Spin.Definitions
public import Spin.Imports
@[expose] public section
noncomputable section
open Filter Topology Finset
namespace Spin

open MeasureTheory

variable {N : ℕ} {V E X : Type} [TopologicalSpace X]

@[simp] theorem Spins.comp_apply (s : Spins N V X) (v : V) (i : Fin N) (x : X) :
    s.comp v i x = (s.coord v i x : ℂ) := rfl

variable [Fintype E]

theorem Graph.pos (G : Graph V E) (s : Spins N V X) (x : X) : 0 < G.weight s x :=
  Real.exp_pos _

/-- A signed permutation of the spin coordinates, simultaneously at all sites.
The reference product of uniform sphere laws admits each such change of variables. -/
def SignedSymmetry [MeasurableSpace X] (s : Spins N V X) (μ : Measure X) : Prop :=
  ∀ (σ : Equiv.Perm (Fin N)) (ε : Fin N → ℝ), (∀ i, ε i ^ 2 = 1) →
    ∃ F : X → X, (∀ v i x, s.coord v i (F x) = ε i * s.coord v (σ i) x) ∧
      ∀ f : C(X,ℂ), (∫ x, f (F x) ∂μ) = ∫ x, f x ∂μ

theorem weight_transform (G : Graph V E) (s : Spins N V X)
    (σ : Equiv.Perm (Fin N)) (ε : Fin N → ℝ) (he : ∀ i, ε i ^ 2 = 1)
    (F : X → X) (hf : ∀ v i x, s.coord v i (F x) = ε i * s.coord v (σ i) x)
    (x : X) : G.weight s (F x) = G.weight s x := by
  change Real.exp _ = Real.exp _
  congr 1
  refine sum_congr rfl fun e _ => ?_
  simp only [Graph.bond, Spins.dot, smul_apply, smul_eq_mul,
    sum_apply, mul_apply, hf]
  congr 1
  refine Eq.trans ?_ (Equiv.sum_comp σ (fun i => s.coord (G.src e) i x * s.coord (G.dst e) i x))
  refine sum_congr rfl fun i _ => ?_
  rw [mul_mul_mul_comm, ← sq, he, one_mul]

end Spin
