-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Spin.Imports
@[expose] public section
noncomputable section
open Filter Topology Finset
namespace Spin

private lemma sequence_norm_decay
    (u : ℕ → ℝ) (hu : ∀ n, 0 ≤ u n)
    (hlog : ∀ n, (u (n + 1)) ^ 2 ≤ u n * u (n + 2))
    (C r : ℝ) (hr : 0 < r)
    (hb : ∀ n, (u n) ^ 2 ≤ C * r ^ (2 * n)) :
    u 1 ≤ r * u 0 := by
  by_contra h
  have hgt : r * u 0 < u 1 := lt_of_not_ge h
  have hu0 : 0 < u 0 := by
    by_contra hn
    have hz : u 0 = 0 :=
      le_antisymm (le_of_not_gt hn) (hu 0)
    have hh : (u 1) ^ 2 ≤ u 0 * u 2 := by
      simpa using hlog 0
    rw [hz] at hh hgt
    nlinarith
  let s : ℝ := u 1 / u 0
  have hs0 : s * u 0 = u 1 := by
    dsimp only [s]
    field_simp [ne_of_gt hu0]
  have hrs : r < s := by
    dsimp only [s]
    exact (lt_div_iff₀ hu0).2 hgt
  have hs : 0 < s := lt_trans hr hrs
  have hratio : ∀ n : ℕ, 0 < u n ∧ s * u n ≤ u (n + 1) := by
    intro n
    induction n with
    | zero =>
        exact ⟨hu0, le_of_eq hs0⟩
    | succ n ih =>
        have hnext : 0 < u (n + 1) :=
          lt_of_lt_of_le (mul_pos hs ih.1) ih.2
        refine ⟨hnext, ?_⟩
        change s * u (n + 1) ≤ u (n + 2)
        have hm := mul_le_mul_of_nonneg_right ih.2 (hu (n + 1))
        by_contra hnot
        have hp : 0 < u n * (s * u (n + 1) - u (n + 2)) :=
          mul_pos ih.1 (sub_pos.mpr (lt_of_not_ge hnot))
        nlinarith only [hm, hlog n, hp]
  have hlower : ∀ n : ℕ, s ^ n * u 0 ≤ u n := by
    intro n
    induction n with
    | zero =>
        simp
    | succ n ih =>
        calc
          s ^ (n + 1) * u 0 = s * (s ^ n * u 0) := by
            rw [pow_succ]
            ring
          _ ≤ s * u n := mul_le_mul_of_nonneg_left ih hs.le
          _ ≤ u (n + 1) := (hratio n).2
  have hlower_sq (n : ℕ) :
      s ^ (2 * n) * (u 0) ^ 2 ≤ C * r ^ (2 * n) := by
    have hnneg : 0 ≤ s ^ n * u 0 :=
      mul_nonneg (pow_nonneg hs.le n) hu0.le
    have hsq : (s ^ n * u 0) ^ 2 ≤ (u n) ^ 2 := by
      simpa only [pow_two] using
        (mul_le_mul (hlower n) (hlower n) hnneg (hu n))
    calc
      s ^ (2 * n) * (u 0) ^ 2 = (s ^ n * u 0) ^ 2 := by
        rw [mul_pow, ← pow_mul, Nat.mul_comm n 2]
      _ ≤ (u n) ^ 2 := hsq
      _ ≤ C * r ^ (2 * n) := hb n
  let q : ℝ := (s / r) ^ 2
  have hq : 1 < q := by
    have hd : 1 < s / r :=
      (lt_div_iff₀ hr).2 (by simpa using hrs)
    dsimp only [q]
    nlinarith only [hd, sq_nonneg (s / r - 1)]
  have hupper (n : ℕ) : q ^ n * (u 0) ^ 2 ≤ C := by
    have hm : q ^ n * (u 0) ^ 2 * r ^ (2 * n) ≤ C * r ^ (2 * n) := by
      calc
        q ^ n * (u 0) ^ 2 * r ^ (2 * n) =
            s ^ (2 * n) * (u 0) ^ 2 := by
          dsimp only [q]
          rw [← pow_mul, div_pow]
          field_simp [ne_of_gt hr]
        _ ≤ C * r ^ (2 * n) := hlower_sq n
    by_contra hnot
    have hp : 0 < (q ^ n * (u 0) ^ 2 - C) * r ^ (2 * n) :=
      mul_pos (sub_pos.mpr (lt_of_not_ge hnot)) (pow_pos hr (2 * n))
    nlinarith only [hm, hp]
  obtain ⟨n, hn⟩ := pow_unbounded_of_one_lt (C / (u 0) ^ 2) hq
  have hn' : C < q ^ n * (u 0) ^ 2 :=
    (div_lt_iff₀ (sq_pos_of_pos hu0)).1 hn
  exact (not_lt_of_ge (hupper n)) hn'

private lemma power_succ_eval
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    (T : E →L[ℂ] E) (x : E) (n : ℕ) :
    (T ^ (n + 1)) x = T ((T ^ n) x) := by
  rw [pow_succ']
  rfl

private lemma power_symmetry
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    (T : E →L[ℂ] E)
    (hs : ∀ x y, inner ℂ (T x) y = inner ℂ x (T y))
    (n : ℕ) (x y : E) :
    inner ℂ ((T ^ n) x) y = inner ℂ x ((T ^ n) y) := by
  induction n generalizing x y with
  | zero =>
      simp
  | succ n ih =>
      calc
        inner ℂ ((T ^ (n + 1)) x) y =
            inner ℂ (T ((T ^ n) x)) y := by
          rw [pow_succ']
          rfl
        _ = inner ℂ ((T ^ n) x) (T y) := hs _ _
        _ = inner ℂ x ((T ^ n) (T y)) := ih x (T y)
        _ = inner ℂ x ((T ^ (n + 1)) y) := by
          rw [pow_succ]
          rfl

private lemma norm_power_sq
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    (T : E →L[ℂ] E)
    (hs : ∀ x y, inner ℂ (T x) y = inner ℂ x (T y))
    (x : E) (n : ℕ) :
    ‖(T ^ n) x‖ ^ 2 = ‖inner ℂ x ((T ^ (2 * n)) x)‖ := by
  have hi :
      inner ℂ ((T ^ n) x) ((T ^ n) x) =
        inner ℂ x ((T ^ (2 * n)) x) := by
    rw [power_symmetry T hs n]
    rw [two_mul, pow_add]
    rfl
  calc
    ‖(T ^ n) x‖ ^ 2 =
        ‖inner ℂ ((T ^ n) x) ((T ^ n) x)‖ := by
      simp [inner_self_eq_norm_sq_to_K, pow_two]
    _ = ‖inner ℂ x ((T ^ (2 * n)) x)‖ := congrArg norm hi

private lemma norm_power_logconvex
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    (T : E →L[ℂ] E)
    (hs : ∀ x y, inner ℂ (T x) y = inner ℂ x (T y))
    (x : E) (n : ℕ) :
    ‖(T ^ (n + 1)) x‖ ^ 2 ≤
      ‖(T ^ n) x‖ * ‖(T ^ (n + 2)) x‖ := by
  have hi :
      inner ℂ ((T ^ (n + 1)) x) ((T ^ (n + 1)) x) =
        inner ℂ ((T ^ n) x) ((T ^ (n + 2)) x) := by
    calc
      inner ℂ ((T ^ (n + 1)) x) ((T ^ (n + 1)) x) =
          inner ℂ (T ((T ^ n) x)) ((T ^ (n + 1)) x) :=
        congrArg
          (fun z : E => inner ℂ z ((T ^ (n + 1)) x))
          (power_succ_eval T x n)
      _ = inner ℂ ((T ^ n) x) (T ((T ^ (n + 1)) x)) := hs _ _
      _ = inner ℂ ((T ^ n) x) ((T ^ (n + 2)) x) :=
        congrArg
          (fun z : E => inner ℂ ((T ^ n) x) z)
          (power_succ_eval T x (n + 1)).symm
  calc
    ‖(T ^ (n + 1)) x‖ ^ 2 =
        ‖inner ℂ ((T ^ (n + 1)) x) ((T ^ (n + 1)) x)‖ := by
      simp [inner_self_eq_norm_sq_to_K, pow_two]
    _ = ‖inner ℂ ((T ^ n) x) ((T ^ (n + 2)) x)‖ :=
      congrArg norm hi
    _ ≤ ‖(T ^ n) x‖ * ‖(T ^ (n + 2)) x‖ :=
      norm_inner_le_norm _ _

theorem norm_decay {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    (T : E →L[ℂ] E) (hs : ∀ x y, inner ℂ (T x) y = inner ℂ x (T y))
    (x : E) (C r : ℝ) (hr : 0 < r) (_hC : 0 ≤ C)
    (hb : ∀ n : ℕ, ‖inner ℂ x ((T ^ n) x)‖ ≤ C * r ^ n) :
    ‖T x‖ ≤ r * ‖x‖ := by
  have hsq (n : ℕ) : ‖(T ^ n) x‖ ^ 2 ≤ C * r ^ (2 * n) := by
    rw [norm_power_sq T hs x n]
    exact hb (2 * n)
  have h := sequence_norm_decay
    (fun n : ℕ => ‖(T ^ n) x‖)
    (fun n => norm_nonneg ((T ^ n) x))
    (norm_power_logconvex T hs x) C r hr hsq
  simpa using h

end Spin
