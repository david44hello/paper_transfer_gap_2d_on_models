-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Spin.Imports
public import Spin.Realization
@[expose] public section
noncomputable section
open Filter Topology Finset
namespace Spin

/-- A bounded above sequence with nondecreasing differences cannot start by increasing. -/
private theorem shift_first_le (a : ℕ → ℝ) (B : ℝ) (hb : ∀ n, a n ≤ B)
    (hc : ∀ n, a (n + 1) - a n ≤ a (n + 2) - a (n + 1)) :
    a 1 ≤ a 0 := by
  have hdiff : Monotone (fun n => a (n + 1) - a n) := monotone_nat_of_le_succ hc
  have hline (n : ℕ) : a 0 + n * (a 1 - a 0) ≤ a n := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [Nat.cast_succ, add_mul, one_mul]
      have hstep : a 1 - a 0 ≤ a (n + 1) - a n := hdiff (Nat.zero_le n)
      linarith only [ih, hstep]
  by_contra! h
  obtain ⟨n, hn⟩ := exists_nat_gt ((B - a 0) / (a 1 - a 0))
  exact (not_le_of_gt ((div_lt_iff₀ (sub_pos.mpr h)).mp hn))
    (by linarith only [hline n, hb n])

variable {A H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

/-- The second difference of the squared norms is itself a squared norm. -/
private theorem shift_orbit_norm_le (x : ℕ → H) (B : ℝ) (hb : ∀ n, ‖x n‖ ≤ B)
    (hs : ∀ n, inner ℂ (x (n + 1)) (x (n + 1)) = inner ℂ (x n) (x (n + 2))) :
    ‖x 1‖ ≤ ‖x 0‖ := by
  refine le_of_sq_le_sq (shift_first_le (fun n => ‖x n‖ ^ 2) (B ^ 2) ?_ ?_) (norm_nonneg _)
  · intro n
    exact pow_le_pow_left₀ (norm_nonneg _) (hb n) _
  · intro n
    have h := sq_nonneg ‖x n - x (n + 2)‖
    rw [@norm_sub_sq ℂ, ← hs n, inner_self_eq_norm_sq] at h
    linarith only [h]

variable [CompleteSpace H]

/-- A shift symmetric for the Gram form of a bounded, total family extends to a
symmetric contraction. The norm estimate on formal sums also handles null relations. -/
theorem shift_extension (v : A → H) (f : A → A)
    (hd : Dense ((Submodule.span ℂ (Set.range v)) : Set H))
    (hs : ∀ i j, inner ℂ (v (f i)) (v j) = inner ℂ (v i) (v (f j)))
    (hb : ∀ i, ‖v i‖ ≤ 1) :
    ∃ T : H →L[ℂ] H, (∀ i, T (v i) = v (f i)) ∧
      (∀ x y, inner ℂ (T x) y = inner ℂ x (T y)) ∧ ‖T‖ ≤ 1 := by
  let E (n : ℕ) := Finsupp.linearCombination ℂ (fun i => v (f^[n] i))
  have hgram (m n : ℕ) (c d : A →₀ ℂ) :
      inner ℂ (E m.succ c) (E n d) = inner ℂ (E m c) (E n.succ d) := by
    simp only [E, Finsupp.linearCombination_apply, Finsupp.sum, sum_inner, inner_sum,
      inner_smul_left, inner_smul_right, Function.iterate_succ_apply', hs]
  have hbound (c : A →₀ ℂ) : ‖E 1 c‖ ≤ 1 * ‖E 0 c‖ := by
    rw [one_mul]
    refine shift_orbit_norm_le (fun n => E n c) (∑ i ∈ c.support, ‖c i‖) ?_
      (fun n => hgram n (n + 1) c c)
    intro n
    simp only [E, Finsupp.linearCombination_apply, Finsupp.sum]
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum ?_)
    intro i _
    rw [norm_smul]
    exact mul_le_of_le_one_right (norm_nonneg _) (hb _)
  have hdense : DenseRange (E 0) := by
    change Dense ((LinearMap.range (Finsupp.linearCombination ℂ v)) : Set H)
    rwa [Finsupp.range_linearCombination]
  let T := (E 1).extendOfNorm (E 0)
  have hT (c : A →₀ ℂ) : T (E 0 c) = E 1 c :=
    LinearMap.extendOfNorm_eq hdense ⟨1, hbound⟩ c
  refine ⟨T, ?_, ?_, LinearMap.opNorm_extendOfNorm_le hdense zero_le_one hbound⟩
  · intro i
    simpa [E] using hT (Finsupp.single i 1)
  · refine isClosed_property2 (p := fun x y => inner ℂ (T x) y = inner ℂ x (T y)) hdense
      (isClosed_eq (by fun_prop) (by fun_prop)) ?_
    intro c d
    rw [hT, hT]
    exact hgram 0 0 c d

end Spin
