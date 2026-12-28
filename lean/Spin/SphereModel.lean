-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Spin.Definitions
public import Spin.Spherical
@[expose] public section
noncomputable section
open Filter Topology Finset
namespace Spin

open MeasureTheory

variable {N : ℕ} [NeZero N]

theorem exists_square_limit {β : ℝ} (hβ : 0 < β) (hN : 2 ≤ N) (o : Fin N) :
    ∃ M : Moments N, SquareLimit M hβ := by
  obtain ⟨M,size,hg,hl⟩ := exists_product_limit hβ o (sphereCoord N)
    (sphereCoord_unit N) (sphereLaw N) (sphere_siteSymmetry hN)
  exact ⟨M,size,hg.tendsto_atTop,hl⟩

theorem periodic_of_square_limit {β : ℝ} (hβ : 0 < β) (hN : 2 ≤ N) (o : Fin N)
    (M : Moments N) (hL : SquareLimit M hβ) (hd : RotorSquares o hβ) :
    ∃ L : Periodic M o hβ, L.rotor := by
  obtain ⟨size,hg,hl⟩ := hL
  exact ⟨productPeriodic hβ o (sphereCoord N) (sphereCoord_unit N) (sphereLaw N)
    (sphere_siteSymmetry hN) M size hg hl, fun n => hd (size n)⟩

variable {V E ι : Type} [Fintype V] [Fintype E] [DecidableEq ι]

/-- Theorem 2.1. Finite graph, nonnegative couplings, independent uniform
reference spins, N ≥ 2, two nonempty disjoint finite sets of labels.
Sites and coordinates can repeat. The distinguished coordinate is arbitrary.
The sole mathematical input is D'Ambrosio's polynomial nonvanishing. -/
theorem finite_sphere (G : Graph V E) (o : Fin N) (x : ι → V) (hN : 2 ≤ N)
    (hd : DAmbrosio ι G (sphereSites N V) (productLaw V (sphereLaw N)) o)
    (a : ι → Fin N) (I J : Finset ι) (hI : I.Nonempty) (hJ : J.Nonempty) (hIJ : Disjoint I J) :
    let s := sphereSites N V
    let μ := productLaw V (sphereLaw N)
    let M := fun S => expect μ (G.weight s) (monomial s x a S)
    let t := (I ×ˢ J).sup' (hI.product hJ)
      (fun p => ‖twoPoint G s μ o (x p.1) (x p.2)‖)
    ‖M (I ∪ J) - M I * M J‖ ≤ 64 ^ (I.card + J.card) *
        ((I.card + J.card).factorial : ℝ) * t :=
  theorem_two_product G (sphereCoord N) (sphereCoord_unit N) (sphereLaw N)
    (sphere_siteSymmetry hN) o x hN hd a I J hI hJ hIJ

/-- Lemma 2.2. For N ≥ 2 on a finite ferromagnetic graph with independent
uniform reference spins, D'Ambrosio's polynomial nonvanishing implies real
stability whenever every real field vector is perpendicular to the distinguished
coordinate and has norm at most one. Under the same hypotheses the Rayleigh
inequality holds for distinct
labels a and b outside K at every real assignment on K. -/
theorem sphere_stability (G : Graph V E) (o : Fin N) (x : ι → V) (hN : 2 ≤ N)
    (hd : DAmbrosio ι G (sphereSites N V) (productLaw V (sphereLaw N)) o)
    (v : ι → Fin N → ℝ) (hv : ∀ i, v i o = 0) (hb : ∀ i, ∑ a, v i a ^ 2 ≤ 1) :
    let m := moment G (sphereSites N V) (productLaw V (sphereLaw N)) o x v
    let f := fun S => (m S).re
    (∀ S, (m S).im = 0) ∧
    (∀ L : Finset ι, ∀ z : ι → ℂ, (∀ i ∈ L, 0 < (z i).im) → poly L m z ≠ 0) ∧
    (∀ (K : Finset ι) (a b : ι), a ∉ K → b ∉ K → a ≠ b → ∀ z,
       evalSub K f z * evalSub K (fun S => f (insert a (insert b S))) z ≤
         evalSub K (fun S => f (insert a S)) z * evalSub K (fun S => f (insert b S)) z) := by
  exact lemma_three G (sphereSites N V) (productLaw V (sphereLaw N)) o x hN
    (product_signed V (sphereCoord N) (sphereCoord_unit N) (sphereLaw N)
      (sphere_siteSymmetry hN)) hd v hv hb

end Spin
