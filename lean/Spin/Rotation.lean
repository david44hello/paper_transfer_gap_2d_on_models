-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Spin.Imports
public import Spin.Transfer
@[expose] public section
noncomputable section
open Filter Topology Finset
namespace Spin

namespace Transfer
variable {N : ℕ} {M : Moments N} {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  (P : Transfer M H)

private def signMatrix (S : Finset (Fin N)) : SpinMatrix N :=
  Matrix.diagonal fun i => if i ∈ S then -1 else 1

private lemma sign_rotation (S : Finset (Fin N)) (hS : Even S.card) :
    Rotation (signMatrix S) := by
  unfold signMatrix
  constructor
  · intro j k
    rw [sum_eq_single_of_mem j (mem_univ _)]
    · by_cases hjk : j = k
      · subst k
        by_cases hj : j ∈ S <;> simp [hj]
      · simp [hjk]
    · intro i _ hij
      simp [hij]
  · rw [Matrix.det_diagonal, Fintype.prod_ite_mem S (fun _ => (-1 : ℝ)), prod_const,
      hS.neg_one_pow]

/-- A half-turn in a coordinate plane negates the spin and fixes every rotation-invariant vector. -/
theorem single_charged (o : Fin N) (hN : 2 ≤ N) : P.v (single o) ∈ P.charged := by
  let : Nontrivial (Fin N) := Fin.nontrivial_iff_two_le.mpr hN
  obtain ⟨i, hi⟩ := exists_ne o
  let g := signMatrix {o, i}
  have hg : Rotation g := sign_rotation {o, i} (by rw [card_pair hi.symm]; exact even_two)
  have hneg : P.act g (P.v (single o)) = -P.v (single o) := by
    rw [P.linear g hg.1 o, sum_eq_single_of_mem o (mem_univ _)]
    · simp [g, signMatrix]
    · intro j _ hj
      simp [g, signMatrix, hj.symm]
  intro x hx
  have h := (P.act g).inner_map_map x (P.v (single o))
  rw [hx g hg, hneg, inner_neg_right] at h
  exact CharZero.neg_eq_self_iff.mp h

/-- In dimension four, simultaneous inversion is itself a rotation. -/
theorem inv_even (hN : N = 4) : P.invariant ≤ P.even := by
  intro x hx
  refine ⟨?_, hx.2⟩
  rintro g rfl
  apply hx.1
  have h : Even (univ : Finset (Fin N)).card := by
    rw [card_univ, Fintype.card_fin, hN]
    exact ⟨2, rfl⟩
  simpa only [signMatrix, mem_univ, ite_true, ← Matrix.diagonal_neg, Matrix.diagonal_one]
    using sign_rotation univ h

end Transfer
end Spin
