-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Spin.Gap
public import Spin.PlaneSpace
public import Spin.FreeApplication
@[expose] public section
noncomputable section
open Filter Topology Finset
namespace Spin

variable {N : ℕ} [NeZero N] {M : Moments N} {o : Fin N} {β : ℝ}
  {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- Theorem 1.1 at fixed positive inverse temperature for N ≥ 3. Limits from
growing even square tori exist. Each has a probability law. Every law with
these moments admits a transfer realization on the bounded-local reflection
completion, with a dense continuous class map and time acting by translation.
For every such limit and every transfer realization with either completion,
the gap comparison holds for any coordinate, given D'Ambrosio on the tori,
Barez and the finite free-square estimate for N = 3, and the joint charged
gap for N ≥ 4. The norm comparisons are above the vacuum. -/
theorem transfer_gap (hN : 3 ≤ N) (hβ : 0 < β) :
    (∃ m : Moments N, SquareLimit m hβ) ∧
    ∀ m : Moments N, SquareLimit m hβ →
      (∃ μ : MeasureTheory.ProbabilityMeasure (Config N), HasMoments μ m) ∧
      (∀ μ : MeasureTheory.ProbabilityMeasure (Config N), HasMoments μ m →
        ∃ (Y : Type) (_ : NormedAddCommGroup Y) (_ : InnerProductSpace ℂ Y) (_ : CompleteSpace Y)
          (P : Transfer m Y) (B : LocalCompletion P),
          B.μ = μ ∧ Nonempty (Completion P) ∧
          ∀ f, Local f → P.T (B.q f) = B.q (fun x => f (fun p => x (p.1+1,p.2)))) ∧
      ∀ (Y : Type) [NormedAddCommGroup Y] [InnerProductSpace ℂ Y] [CompleteSpace Y]
        (P : Transfer m Y), (Nonempty (Completion P) ∨ Nonempty (LocalCompletion P)) →
        ∀ i : Fin N, RotorSquares i hβ →
        (N = 3 → BarezSquare β m) → (N = 3 → FreeDecay N β) → (4 ≤ N → ChargedGap P) →
        (∀ h : ℕ, 0 < axial m i h) ∧
        Tendsto (fun h : ℕ => -Real.log (axial m i h) / h) atTop (𝓝 (spinMass m i)) ∧
        0 < P.fullNorm ∧ 0 < P.invNorm ∧
        0 < fullMass P ∧ fullMass P = spinMass m i ∧
        spinMass m i ≤ invMass P ∧ invMass P ≤ 2 * spinMass m i := by
  obtain ⟨hex, hP⟩ := periodic_local_realization N hN β hβ
  refine ⟨hex, fun m L => ?_⟩
  obtain ⟨hμ,hB⟩ := hP m L
  refine ⟨hμ, fun μ hm => ?_, ?_⟩
  · obtain ⟨Y,g,j,t,P,B,he,hc,_,ha⟩ := hB μ hm
    exact ⟨Y,g,j,t,P,B,he,hc,fun f hf => (ha f hf).1⟩
  intro Y _ _ _ P hC i hd hb h3 h4
  have hc : Nonempty (Completion P) := by
    exact hC.elim id (fun B => B.elim fun b => (bounded_local_completion hβ L P b).2)
  obtain ⟨C⟩ := hc
  obtain ⟨seq,rotor⟩ := periodic_of_square_limit hβ (by omega) i m L hd
  exact theorem_one P C hN hβ seq rotor (fun e => free_application (hb e) (h3 e)) h4

/-- Remark 1.2 for four components and positive inverse temperature. In the
unit sphere model on growing even square tori with its limiting reflection realization on a complex Hilbert
space and continuous-observable completion, use D'Ambrosio, the
charged gap and the inversion-even norm estimate of ExactO4. -/
theorem inversion_four (P : Transfer M H) (C : Completion P)
    (hN : N = 4) (hβ : 0 < β) (L : SquareLimit M hβ) (hd : RotorSquares o hβ)
    (h4 : ChargedGap P) (he : ExactO4 P o) :
    invMass P = 2 * spinMass M o := by
  obtain ⟨seq,rotor⟩ := periodic_of_square_limit hβ (by omega) o M L hd
  exact four_components P C hN hβ seq rotor h4 he

/-- Theorem 1.1 for fixed N ≥ 4 and a fixed coordinate. Give transfer data
for real β. The periodic limit on growing even square tori, its completion,
D'Ambrosio's input and the charged gap are assumed for β > 0 only.
The joint charged law then implies
the three one-loop laws. The data at β ≤ 0 do not affect the limit. -/
theorem one_loop_sphere {Y : ℝ → Type} [∀ b, NormedAddCommGroup (Y b)]
    [∀ b, InnerProductSpace ℂ (Y b)] [∀ b, CompleteSpace (Y b)]
    (m : ℝ → Moments N) (o : Fin N) (P : ∀ b, Transfer (m b) (Y b))
    (hN : 4 ≤ N) (C : ∀ b, 0 < b → Completion (P b))
    (L : ∀ b, ∀ hb : 0 < b, SquareLimit (m b) hb)
    (hd : ∀ b, ∀ hb : 0 < b, RotorSquares o hb)
    (hg : ∀ b, 0 < b → ChargedGap (P b))
    (hl : ChargedLaw N (fun b => (P b).chargeNorm)) :
    OneLoop N (fun b => fullMass (P b)) ∧ OneLoop N (fun b => spinMass (m b) o) ∧
      OneLoop N (fun b => invMass (P b)) := by
  choose seq rotor using fun b (hb : 0 < b) =>
    periodic_of_square_limit hb (by omega) o (m b) (L b hb) (hd b hb)
  exact one_loop m o P hN C seq rotor hg hl

end Spin
