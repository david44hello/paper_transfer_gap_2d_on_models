-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Spin.Imports
@[expose] public section
noncomputable section
open Filter Topology Finset
namespace Spin

/-- The two values of a spin sign, with `true` representing +1. -/
def isingSign (b : Bool) : ℝ := if b then 1 else -1

section
variable {V E : Type}

/-- Pointwise Boolean equality is multiplication in the sign representation. -/
private theorem isingSign_beq (b c : Bool) :
    isingSign (b == c) = isingSign b * isingSign c := by
  cases b <;> cases c <;> simp [isingSign]

private def isingPair (u v : V) (s : V → Bool) : ℝ :=
  isingSign (s u) * isingSign (s v)

private theorem isingPair_cases (u v : V) (s : V → Bool) :
    isingPair u v s = 1 ∨ isingPair u v s = -1 := by
  unfold isingPair
  cases s u <;> cases s v <;> simp [isingSign]

private theorem isingPair_mul (u v : V) (s t : V → Bool) :
    isingPair u v (fun i => s i == t i) = isingPair u v s * isingPair u v t := by
  simp only [isingPair, isingSign_beq]
  ring

private theorem ising_expand (b p : ℝ) (hp : p = 1 ∨ p = -1) :
    Real.exp (b * p) = Real.cosh b + Real.sinh b * p := by
  rcases hp with rfl | rfl
  · rw [mul_one, mul_one, Real.cosh_add_sinh]
  · rw [mul_neg_one, mul_neg_one, ← sub_eq_add_neg, Real.cosh_sub_sinh]

variable [Fintype V] [DecidableEq V]

/-- A negative value of a sign product gives a permutation reversing its sign. -/
private theorem ising_sum_nonneg (f : (V → Bool) → ℝ)
    (hf : ∀ s t : V → Bool, f (fun i => s i == t i) = f s * f t) :
    0 ≤ ∑ s, f s := by
  by_cases h : ∀ s, 0 ≤ f s
  · exact sum_nonneg fun s _ => h s
  push Not at h
  obtain ⟨t, ht⟩ := h
  have flip : Function.Involutive (fun s : V → Bool => fun i => s i == t i) := by
    intro s
    funext i
    change ((s i == t i) == t i) = s i
    cases s i <;> cases t i <;> rfl
  by_contra! hneg
  apply hneg.not_ge
  calc
    0 ≤ (∑ s, f s) * f t := (mul_pos_of_neg_of_neg hneg ht).le
    _ = ∑ s, f s := by
      rw [sum_mul]
      simp_rw [← hf]
      exact flip.bijective.sum_comp f

/-- Inserting an edge produces two sums with nonnegative coefficients. Their
observables are the original sign product and its product with the new pair. -/
private theorem ising_weighted_nonneg [DecidableEq E] (x y : E → V) (J : E → ℝ)
    (hJ : ∀ e, 0 ≤ J e) (F : Finset E) (f : (V → Bool) → ℝ)
    (hf : ∀ s t : V → Bool, f (fun i => s i == t i) = f s * f t) :
    0 ≤ ∑ s, f s * Real.exp (∑ e ∈ F, J e * isingPair (x e) (y e) s) := by
  induction F using Finset.induction_on generalizing f with
  | empty => simpa only [sum_empty, Real.exp_zero, mul_one] using ising_sum_nonneg f hf
  | @insert e F he ih =>
    have hpair := ih (fun s => f s * isingPair (x e) (y e) s) (by
      intro s t
      rw [hf, isingPair_mul]
      ring)
    refine (add_nonneg (mul_nonneg (Real.cosh_pos (J e)).le (ih f hf))
      (mul_nonneg (Real.sinh_nonneg_iff.mpr (hJ e)) hpair)).trans_eq ?_
    rw [mul_sum, mul_sum, ← sum_add_distrib]
    refine sum_congr rfl fun s _ => ?_
    rw [sum_insert he, Real.exp_add, ising_expand _ _ (isingPair_cases _ _ _)]
    ring

end

/-- After subtracting the comparison term, the distinguished edge cancels
against its own exponential, leaving the deleted-edge weight divided by cosh. -/
private theorem ising_restore (b p r : ℝ) (hp : p = 1 ∨ p = -1) :
    Real.cosh b * (p * Real.exp (b * p + r) - Real.tanh b * Real.exp (b * p + r)) =
      p * Real.exp r := by
  have h : Real.cosh b * p - Real.sinh b = p * Real.exp (-(b * p)) := by
    rcases hp with rfl | rfl
    · rw [mul_one, mul_one, one_mul, Real.cosh_sub_sinh]
    · rw [mul_neg_one, mul_neg_one, neg_neg, neg_one_mul, ← Real.cosh_add_sinh]
      ring
  rw [← sub_mul, ← mul_assoc, mul_sub, Real.tanh_eq_sinh_div_cosh,
    mul_div_cancel₀ _ (Real.cosh_pos b).ne', h, mul_assoc, ← Real.exp_add, neg_add_cancel_left]

/-- For nonnegative couplings, the unnormalized correlation across an edge
is at least its single-edge correlation times the partition function. -/
theorem ising_edge_correlation {V E : Type} [Fintype V] [DecidableEq V]
    [Fintype E] [DecidableEq E] (x y : E → V) (J : E → ℝ)
    (hJ : ∀ e, 0 ≤ J e) (a : E) :
    (∑ s : V → Bool, Real.tanh (J a) *
      Real.exp (∑ e, J e * isingSign (s (x e)) * isingSign (s (y e)))) ≤
    ∑ s : V → Bool, isingSign (s (x a)) * isingSign (s (y a)) *
      Real.exp (∑ e, J e * isingSign (s (x e)) * isingSign (s (y e))) := by
  have hterm (e : E) (s : V → Bool) :
      J e * isingSign (s (x e)) * isingSign (s (y e)) = J e * isingPair (x e) (y e) s :=
    mul_assoc _ _ _
  simp_rw [hterm]
  apply sub_nonneg.mp
  apply nonneg_of_mul_nonneg_right _ (Real.cosh_pos (J a))
  refine (ising_weighted_nonneg x y J hJ (univ.erase a) (isingPair (x a) (y a))
    (isingPair_mul _ _)).trans_eq ?_
  rw [← sum_sub_distrib, mul_sum]
  refine sum_congr rfl fun s _ => ?_
  rw [← add_sum_erase univ (fun e => J e * isingPair (x e) (y e) s) (mem_univ a)]
  exact (ising_restore _ _ _ (isingPair_cases (x a) (y a) s)).symm

end Spin
