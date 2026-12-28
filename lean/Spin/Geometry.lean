-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Spin.Imports
@[expose] public section
noncomputable section
open Filter Topology Finset
namespace Spin

variable {N : ℕ}

theorem letter_bound (o : Fin N) (s v : Fin N → ℝ)
    (hs : ∑ i, s i ^ 2 = 1) (hv : ∑ i, v i ^ 2 ≤ 1) (ho : v o = 0) :
    ‖((∑ i, v i * s i : ℝ) : ℂ) - Complex.I * (s o : ℂ)‖ ≤ 1 := by
  rw [← Finset.sum_erase_add _ _ (Finset.mem_univ o)] at hs
  rw [← Finset.sum_erase_add _ _ (Finset.mem_univ o), ho,
    zero_pow (by decide : (2 : ℕ) ≠ 0), add_zero] at hv
  have hd : (∑ i ∈ univ.erase o, v i * s i) ^ 2 ≤
      ∑ i ∈ univ.erase o, s i ^ 2 :=
    (Finset.sum_mul_sq_le_sq_mul_sq (univ.erase o) v s).trans
      (mul_le_of_le_one_left (sum_nonneg fun i _ => sq_nonneg (s i)) hv)
  have h := add_le_add hd (le_refl (s o ^ 2))
  rw [hs] at h
  rw [← Finset.sum_erase_add _ _ (Finset.mem_univ o), ho, zero_mul, add_zero]
  refine le_of_sq_le_sq ?_ zero_le_one
  rw [Complex.sq_norm, one_pow]
  simpa only [Complex.normSq_apply, Complex.sub_re, Complex.sub_im,
    Complex.ofReal_re, Complex.ofReal_im, Complex.mul_re, Complex.mul_im,
    Complex.I_re, Complex.I_im, zero_mul, one_mul, sub_zero, zero_add,
    add_zero, zero_sub, neg_mul_neg, pow_two] using h

theorem dot_bound (v w : Fin N → ℝ)
    (hv : ∑ i, v i ^ 2 ≤ 1) (hw : ∑ i, w i ^ 2 ≤ 1) :
    |∑ i, v i * w i| ≤ 1 := by
  refine le_of_sq_le_sq ?_ zero_le_one
  rw [sq_abs, one_pow]
  calc
    _ ≤ (∑ i, v i ^ 2) * (∑ i, w i ^ 2) :=
      Finset.sum_mul_sq_le_sq_mul_sq univ v w
    _ ≤ ∑ i, w i ^ 2 :=
      mul_le_of_le_one_left (sum_nonneg fun i _ => sq_nonneg (w i)) hv
    _ ≤ 1 := hw

end Spin
