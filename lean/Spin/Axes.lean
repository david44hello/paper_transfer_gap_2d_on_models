-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Spin.Imports
public import Spin.Model
public import Spin.Pair
public import Spin.Geometry
@[expose] public section
noncomputable section
open Filter Topology Finset
namespace Spin

variable {N : ℕ} {V X : Type} [TopologicalSpace X]

theorem norm_letter [CompactSpace X] (s : Spins N V X) (u : V) (o : Fin N) (v : Fin N → ℝ)
    (h : v o = 0) (hb : ∑ i, v i ^ 2 ≤ 1) (x : X) :
    ‖letter o (s.comp u) v x‖ ≤ 1 := by
  simpa only [letter, sub_apply, sum_apply, smul_apply, smul_eq_mul, Spins.comp_apply,
    Complex.ofReal_sum, Complex.ofReal_mul] using
    letter_bound o (fun i => s.coord u i x) v (s.unit u x) hb h

variable [CompactSpace X]

/-- Recover a coordinate using the zero direction or two opposite unit directions. -/
theorem axes (s : Spins N V X) (u : V) (o a : Fin N) :
    ∃ (v : Bool → Fin N → ℝ) (w : Bool → ℂ),
      (∀ b, v b o = 0) ∧ (∀ b, ∑ i, v b i ^ 2 ≤ 1) ∧
      ‖w true‖ + ‖w false‖ ≤ 1 ∧
      s.comp u a = w true • letter o (s.comp u) (v true) + w false • letter o (s.comp u) (v false) := by
  by_cases ha : a = o
  · subst a
    refine ⟨fun _ _ => 0, fun b => if b then Complex.I else 0, by simp, by simp, by simp, ?_⟩
    simp [letter, smul_smul]
  · let v : Bool → Fin N → ℝ := fun b i => if i = a then (if b then 1 else -1) else 0
    let w : Bool → ℂ := fun b => if b then 1 / 2 else -(1 / 2)
    refine ⟨v, w, ?_, ?_, ?_, ?_⟩
    · simp [v, Ne.symm ha]
    · intro b
      cases b <;> simp [v, ite_pow]
    · norm_num [w, norm_div, Complex.norm_two]
    · simp [letter, v, w, apply_ite Complex.ofReal, ite_smul]
      module

theorem field_convert (s : Spins N V X) (u : V) (o : Fin N) (v : Fin N → ℝ)
    (z : ℂ) :
    z • letter o (s.comp u) v = (-Complex.I * z) •
      (s.comp u o + Complex.I • (∑ i, (v i : ℂ) • s.comp u i)) := by
  have hi : (-Complex.I * z) * Complex.I = z := by
    rw [mul_right_comm, neg_mul, Complex.I_mul_I, neg_neg, one_mul]
  rw [letter, smul_sub, smul_add, smul_smul, smul_smul, hi, neg_mul, mul_comm Complex.I z,
    neg_smul, sub_eq_add_neg, add_comm]

end Spin
