-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Spin.Imports
public import Spin.Definitions
@[expose] public section
noncomputable section
open Filter Topology Finset
namespace Spin

/-- A half of the torus, indexed by distance from the bond between rows 0 and 1. -/
abbrev Side (k : ℕ) := Fin (k+2) × ZMod (2*k+4)

variable {k : ℕ}

def leftSite (p : Side k) : Vertex k := (-((p.1.val : ℕ) : ZMod (2*k+4)), p.2)

def rightSite (p : Side k) : Vertex k := (((p.1.val : ℕ) : ZMod (2*k+4))+1, p.2)

private theorem rowCast_injective (k : ℕ) :
    Function.Injective (fun i : Fin (k+2) => (i.val : ZMod (2*k+4))) := by
  intro i j h
  apply Fin.ext
  have hval := congrArg ZMod.val h
  rwa [ZMod.val_natCast_of_lt (show i.val < 2*k+4 by omega),
    ZMod.val_natCast_of_lt (show j.val < 2*k+4 by omega)] at hval

private theorem leftSite_ne_rightSite (p q : Side k) : leftSite p ≠ rightSite q := by
  intro h
  have hrow : -(p.1.val : ZMod (2*k+4)) = (q.1.val : ZMod (2*k+4)) + 1 :=
    congrArg Prod.fst h
  rw [neg_eq_iff_add_eq_zero, ← Nat.cast_add_one, ← Nat.cast_add,
    ZMod.natCast_eq_zero_iff] at hrow
  exact Nat.not_dvd_of_pos_of_lt (by omega) (by omega) hrow

/-- The two halves cover the torus once, with equal indices paired by bond reflection. -/
def halves (k : ℕ) : Side k ⊕ Side k ≃ Vertex k :=
  Equiv.ofBijective (Sum.elim (leftSite (k := k)) (rightSite (k := k))) (by
    refine (Fintype.bijective_iff_injective_and_card _).mpr ⟨?_, ?_⟩
    · refine Sum.elim_injective.mpr ⟨?_, ?_, leftSite_ne_rightSite⟩
      · intro p q h
        simp only [leftSite, Prod.mk.injEq, neg_inj] at h
        exact Prod.ext (rowCast_injective k h.1) h.2
      · intro p q h
        simp only [rightSite, Prod.mk.injEq, add_left_inj] at h
        exact Prod.ext (rowCast_injective k h.1) h.2
    · simp only [Side, Vertex, Fintype.card_sum, Fintype.card_prod, Fintype.card_fin,
        ZMod.card]
      ring)

theorem left_next (t : Fin (k+1)) (u : ZMod (2*k+4)) :
    leftSite (t.succ,u) + (1,0) = leftSite (t.castSucc,u) := by
  simp [leftSite, Prod.mk_add_mk]

theorem right_next (t : Fin (k+1)) (u : ZMod (2*k+4)) :
    rightSite (t.castSucc,u) + (1,0) = rightSite (t.succ,u) := by
  simp [rightSite, Prod.mk_add_mk]

theorem cross_zero (u : ZMod (2*k+4)) :
    leftSite (0,u) + (1,0) = rightSite (0,u) := by
  simp [leftSite, rightSite, Prod.mk_add_mk]

theorem cross_last (u : ZMod (2*k+4)) :
    rightSite (Fin.last (k+1),u) + (1,0) = leftSite (Fin.last (k+1),u) := by
  simp only [rightSite, leftSite, Prod.mk_add_mk, add_zero, Fin.val_last,
    Prod.mk.injEq, and_true, eq_neg_iff_add_eq_zero]
  rw [← Nat.cast_add_one, ← Nat.cast_add_one, ← Nat.cast_add,
    show k+1+1+1+(k+1) = 2*k+4 by omega, ZMod.natCast_self]

end Spin
