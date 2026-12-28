-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Spin.SiteProof
public import Spin.BondProof
public import Spin.WordProps
public import Spin.PositiveTransfer
public import Spin.ShiftExtension
public import Spin.RotationLimit
public import Spin.ClassMap
public import Spin.Inputs.Published
@[expose] public section
noncomputable section
open Filter Topology Finset
namespace Spin

variable {N : ℕ} [NeZero N] {M : Moments N} {β : ℝ}

private theorem build_transfer (hN : 2 ≤ N) (o : Fin N) (hβ : 0 < β) (L : SquareLimit M hβ)
    {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (S : WordSpace M H) : ∃ P : Transfer M H, Nonempty (Completion P) := by
  obtain ⟨T,hT,hs,hc⟩ := shift_extension S.v forward S.dense
    (shift_symmetric hβ hN o L S) (word_bound hβ hN o L S)
  obtain ⟨U,hU⟩ := rotation_exists hβ L S
  let P : Transfer M H := {
    T := T
    e := S.v []
    v := S.v
    unit := word_unit hβ hN o L S
    empty := rfl
    vacuum := hT []
    symm := hs
    positive := shift_positive S T hT (Bond.bond_positive hβ L)
    contraction := hc
    reflect_form := shift_inner S T hT
    act := U
    commute := fun g hg => shift_commute S T hT (U g) g (hU g hg)
    pullback := hU }
  obtain ⟨Q,hQ,hw⟩ := class_map hβ L S
  exact ⟨P, ⟨{
    Y := FutureSpace N
    c := coordF N
    real_coord := coordF_real N
    separates := coordF_separates N
    Q := Q
    dense := hQ
    project := hw }⟩⟩

/-- The periodic setup of Theorem 1.1 and Section 3. For N ≥ 3 and every
positive inverse temperature, a limit of moments of even square tori exists.
Every such limit admits a site-reflection realization, with a nonnegative
self-adjoint contraction, orthogonal substitutions and a continuous class map
with dense range. No decay or polynomial nonvanishing input is required. -/
theorem periodic_realization (N : ℕ) [NeZero N] (hN : 3 ≤ N) (β : ℝ) (hβ : 0 < β) :
    (∃ M : Moments N, SquareLimit M hβ) ∧
    ∀ M : Moments N, SquareLimit M hβ →
      ∃ (H : Type) (_ : NormedAddCommGroup H) (_ : InnerProductSpace ℂ H) (_ : CompleteSpace H)
        (P : Transfer M H), Nonempty (Completion P) := by
  let o : Fin N := ⟨0, by omega⟩
  have hn : 2 ≤ N := by omega
  refine ⟨exists_square_limit hβ hn o, ?_⟩
  intro M L
  obtain ⟨H,g,p,t,⟨S⟩⟩ := SiteCut.site_completion hβ L
  exact ⟨H,g,p,t,build_transfer hn o hβ L S⟩

end Spin
