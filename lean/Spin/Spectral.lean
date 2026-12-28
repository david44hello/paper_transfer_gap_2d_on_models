-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Spin.Imports
@[expose] public section
noncomputable section
open Filter Topology Finset
namespace Spin

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]

/-- The two-step induction writes the next power as a conjugate of a positive operator. -/
private theorem power_positive (T : E →L[ℂ] E)
    (hs : ∀ x y, inner ℂ (T x) y = inner ℂ x (T y))
    (hp : ∀ x, 0 ≤ (inner ℂ x (T x)).re) (n : ℕ) : (T ^ n).IsPositive := by
  have hT : T.IsPositive := by
    refine ⟨hs, fun x => ?_⟩
    change 0 ≤ (inner ℂ (T x) x).re
    rw [hs]
    exact hp x
  induction n using Nat.twoStepInduction with
  | zero => simp
  | one => simpa using hT
  | more n ih _ =>
    have h := ih.conj_adjoint T
    rw [ContinuousLinearMap.isSelfAdjoint_iff'.mp hT.isSelfAdjoint] at h
    rw [pow_succ' T (n + 1), pow_succ]
    exact h

omit [CompleteSpace E] in
/-- Real Cauchy–Schwarz for the positive semidefinite form induced by S. -/
private theorem form_cauchy {S : E →L[ℂ] E} (hS : S.IsPositive) (x y : E) :
    (inner ℂ x (S y)).re ^ 2 ≤ (inner ℂ x (S x)).re * (inner ℂ y (S y)).re := by
  have hsymm : (inner ℂ y (S x)).re = (inner ℂ x (S y)).re := by
    rw [← hS.inner_left_eq_inner_right]
    exact inner_re_symm (𝕜 := ℂ) _ _
  have hquad (t : ℝ) : 0 ≤ (inner ℂ x (S x)).re * (t * t) +
      (2 * (inner ℂ x (S y)).re) * t + (inner ℂ y (S y)).re := by
    have ht : 0 ≤ (inner ℂ ((t : ℂ) • x + y) (S ((t : ℂ) • x + y))).re :=
      hS.re_inner_nonneg_right _
    simp only [map_add, map_smul, inner_add_left, inner_add_right, inner_smul_left,
      inner_smul_right, Complex.conj_ofReal, Complex.add_re, Complex.mul_re,
      Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero, hsymm] at ht
    linarith only [ht]
  have hd := discrim_le_zero hquad
  unfold discrim at hd
  linarith only [hd]

theorem spatial (T : E →L[ℂ] E) (hs : ∀ x y, inner ℂ (T x) y = inner ℂ x (T y))
    (hp : ∀ x, 0 ≤ (inner ℂ x (T x)).re) (v w : E) (n : ℕ)
    (he : (inner ℂ w ((T ^ n) w)).re = (inner ℂ v ((T ^ n) v)).re) :
    |(inner ℂ v ((T ^ n) w)).re| ≤ (inner ℂ v ((T ^ n) v)).re := by
  have hpow := power_positive T hs hp n
  refine abs_le_of_sq_le_sq ?_ ?_
  · have h := form_cauchy hpow v w
    rw [he, ← sq] at h
    exact h
  · exact hpow.re_inner_nonneg_right v

/-- For the form induced by T^n, the two vectors v and T v give three consecutive moments. -/
private theorem moment_log_convex (T : E →L[ℂ] E)
    (hs : ∀ x y, inner ℂ (T x) y = inner ℂ x (T y))
    (hp : ∀ x, 0 ≤ (inner ℂ x (T x)).re) (v : E) (n : ℕ) :
    (inner ℂ v ((T ^ (n + 1)) v)).re ^ 2 ≤
      (inner ℂ v ((T ^ n) v)).re * (inner ℂ v ((T ^ (n + 2)) v)).re := by
  have h := form_cauchy (power_positive T hs hp n) v (T v)
  rw [hs] at h
  rw [pow_succ' T (n + 1), pow_succ]
  exact h

/-- The reciprocal consecutive ratios decrease, so any shifted product of them
is bounded by the product of the same length starting at zero. -/
private theorem reciprocal_submultiplicative (a : ℕ → ℝ) (hpos : ∀ n, 0 < a n)
    (hlc : ∀ n, a (n + 1) ^ 2 ≤ a n * a (n + 2)) :
    Submultiplicative (fun n => a 0 / a n) := by
  have hratio : Antitone (fun n => a n / a (n + 1)) := by
    refine antitone_nat_of_succ_le fun n => ?_
    apply (div_le_div_iff₀ (hpos (n + 2)) (hpos (n + 1))).2
    rw [← sq]
    exact hlc n
  have hdiv (i j : ℕ) : 0 ≤ a i / a j := div_nonneg (hpos i).le (hpos j).le
  intro m n
  induction n with
  | zero => simp [div_self (hpos 0).ne']
  | succ n ih =>
    calc
      a 0 / a (m + (n + 1)) =
          a 0 / a (m + n) * (a (m + n) / a (m + n + 1)) :=
        (div_mul_div_cancel₀ (hpos (m + n)).ne').symm
      _ ≤ (a 0 / a m * (a 0 / a n)) * (a n / a (n + 1)) :=
        mul_le_mul ih (hratio (Nat.le_add_left n m)) (hdiv _ _)
          (mul_nonneg (hdiv _ _) (hdiv _ _))
      _ = a 0 / a m * (a 0 / a (n + 1)) := by
        rw [mul_assoc, div_mul_div_cancel₀ (hpos n).ne']

/-- Fekete's lemma applied to a(0)/a(n) yields both a limit and an estimate
at every index, with the original mass a(0) restored. -/
private theorem scalar_rate (a : ℕ → ℝ) (hpos : ∀ n, 0 < a n)
    (hlc : ∀ n, a (n + 1) ^ 2 ≤ a n * a (n + 2)) (hbound : ∀ n, a n ≤ a 0) :
    ∃ r : ℝ, 0 < r ∧ r ≤ 1 ∧ (∀ n : ℕ, a n ≤ a 0 * r ^ n) ∧
      Tendsto (fun n : ℕ => a n ^ ((n : ℝ)⁻¹)) atTop (𝓝 r) := by
  let b (n : ℕ) := a 0 / a n
  have hb1 (n : ℕ) : 1 ≤ b n := (one_le_div (hpos n)).2 (hbound n)
  have hb (n : ℕ) : 0 ≤ b n := zero_le_one.trans (hb1 n)
  have hsub : Submultiplicative b := reciprocal_submultiplicative a hpos hlc
  have hlim := hsub.tendsto_lim hb
  have hl1 : 1 ≤ hsub.lim :=
    ge_of_tendsto' hlim fun n => Real.one_le_rpow (hb1 n) (by positivity)
  have hlpos : 0 < hsub.lim := zero_lt_one.trans_le hl1
  refine ⟨hsub.lim⁻¹, inv_pos.mpr hlpos, inv_le_one_of_one_le₀ hl1, ?_, ?_⟩
  · intro n
    by_cases hn : n = 0
    · simp [hn]
    have he : hsub.lim ^ n ≤ a 0 / a n := calc
      _ ≤ (b n ^ (n : ℝ)⁻¹) ^ n := pow_le_pow_left₀ hlpos.le (hsub.lim_le_rpow hb hn) n
      _ = b n := Real.rpow_inv_natCast_pow (hb n) hn
    rw [inv_pow, ← div_eq_mul_inv, le_div_iff₀ (pow_pos hlpos n), mul_comm]
    exact (le_div_iff₀ (hpos n)).mp he
  · have hmass : Tendsto (fun n : ℕ => a 0 ^ (n : ℝ)⁻¹) atTop (𝓝 1) :=
      ((Real.continuous_const_rpow (hpos 0).ne').tendsto' 0 1 (Real.rpow_zero _)).comp
        tendsto_inv_atTop_nhds_zero_nat
    rw [← one_div]
    refine (hmass.div hlim hlpos.ne').congr fun n => ?_
    change a 0 ^ (n : ℝ)⁻¹ / b n ^ (n : ℝ)⁻¹ = a n ^ (n : ℝ)⁻¹
    rw [← Real.div_rpow (hpos 0).le (hb n), show a 0 / b n = a n from
      div_div_cancel₀ (hpos 0).ne']

theorem spin_rate (T : E →L[ℂ] E) (hs : ∀ x y, inner ℂ (T x) y = inner ℂ x (T y))
    (hp : ∀ x, 0 ≤ (inner ℂ x (T x)).re) (hn : ‖T‖ ≤ 1)
    (v : E) (h1 : 0 < (inner ℂ v (T v)).re) :
    ∃ r : ℝ, 0 < r ∧ r ≤ 1 ∧
      (∀ n : ℕ, 0 < (inner ℂ v ((T ^ n) v)).re) ∧
      (∀ n : ℕ, (inner ℂ v ((T ^ n) v)).re ≤ ‖v‖ ^ 2 * r ^ n) ∧
      Tendsto (fun n : ℕ => (inner ℂ v ((T ^ n) v)).re ^ ((n : ℝ)⁻¹)) atTop (𝓝 r) := by
  let a (n : ℕ) := (inner ℂ v ((T ^ n) v)).re
  have hz : a 0 = ‖v‖ ^ 2 := by
    simp only [a, pow_zero, one_apply_eq_self]
    exact inner_self_eq_norm_sq (𝕜 := ℂ) v
  have hnorm (n : ℕ) : ‖(T ^ n) v‖ ≤ ‖v‖ := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [pow_succ', mul_apply_eq_comp]
      exact (T.le_of_opNorm_le_of_le hn ih).trans_eq (one_mul _)
  have hbound (n : ℕ) : a n ≤ a 0 := by
    rw [hz, sq]
    exact (re_inner_le_norm (𝕜 := ℂ) v ((T ^ n) v)).trans
      (mul_le_mul_of_nonneg_left (hnorm n) (norm_nonneg v))
  have hlc : ∀ n, a (n + 1) ^ 2 ≤ a n * a (n + 2) := moment_log_convex T hs hp v
  have ha1 : 0 < a 1 := by simpa only [a, pow_one] using h1
  have hpos (n : ℕ) : 0 < a n := by
    induction n using Nat.twoStepInduction with
    | zero => exact ha1.trans_le (hbound 1)
    | one => exact ha1
    | more n ih ih' =>
      exact pos_of_mul_pos_right ((sq_pos_of_pos ih').trans_le (hlc n)) ih.le
  obtain ⟨r, hr, hr1, hub, hlim⟩ := scalar_rate a hpos hlc hbound
  rw [hz] at hub
  exact ⟨r, hr, hr1, hpos, hub, hlim⟩

end Spin
