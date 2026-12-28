-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Spin.Imports
public import Spin.Realization
@[expose] public section
noncomputable section
open Filter Topology Finset
namespace Spin

variable {N : ℕ} {M : Moments N} {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

private theorem advance_forward_step (n : ℕ) (z : Future N) :
    advance n (forward z) = advance (n + 1) z := by
  simp [advance, forward, List.map_map, Function.comp_def, add_assoc, add_comm (1 : ℤ)]

/-- A closed property extends from all finite linear combinations of word vectors. -/
private theorem of_word_combinations (S : WordSpace M H) {P : H → Prop}
    (hc : IsClosed {x | P x})
    (hs : ∀ (I : Type) [Fintype I] (w : I → Future N) (c : I → ℂ),
      P (∑ i, c i • S.v (w i))) (x : H) : P x := by
  refine closure_minimal ?_ hc (S.dense x)
  intro y hy
  obtain ⟨c, rfl⟩ := Finsupp.mem_span_range_iff_exists_finsupp.mp hy
  change P (∑ w ∈ c.support, c w • S.v w)
  rw [← Finset.sum_coe_sort]
  exact hs c.support (fun w => w.val) (fun w => c w.val)

/-- Shifting the sites commutes with substitution at each occurrence of a spin. -/
private theorem shift_rotate (T : H →L[ℂ] H) (g : SpinMatrix N) (w : Future N)
    (v v' : Future N → H) (h : ∀ z, T (v z) = v' (forward z)) :
    T (rotateWord g w v) = rotateWord g (forward w) v' := by
  induction w generalizing v v' with
  | nil => simpa only [rotateWord, forward, List.map_nil] using h []
  | cons a w ih =>
    simp only [rotateWord, forward, List.map_cons, map_sum, map_smul]
    refine sum_congr rfl fun j _ => ?_
    apply congrArg ((g a.2 j : ℂ) • ·)
    apply ih
    intro z
    exact h ((a.1, j) :: z)

/-- Powers of the shift reproduce the reflected moments at every time separation. -/
theorem shift_inner [CompleteSpace H] (S : WordSpace M H) (T : H →L[ℂ] H)
    (ht : ∀ w, T (S.v w) = S.v (forward w)) (w z : Future N) (n : ℕ) :
    inner ℂ (S.v w) ((T ^ n) (S.v z)) = M (reflect w ++ advance n z) := by
  induction n generalizing z with
  | zero =>
    rw [pow_zero]
    exact S.gram w z
  | succ n ih =>
    rw [pow_succ]
    change inner ℂ (S.v w) ((T ^ n) (T (S.v z))) = _
    rw [ht, ih, advance_forward_step]

/-- Bond reflection positivity gives a nonnegative quadratic form for the shift. -/
theorem shift_positive [CompleteSpace H] (S : WordSpace M H) (T : H →L[ℂ] H)
    (ht : ∀ w, T (S.v w) = S.v (forward w)) (hp : ReflectionPositive M 1) :
    ∀ x : H, 0 ≤ (inner ℂ x (T x)).re := by
  refine of_word_combinations S (P := fun x => 0 ≤ (inner ℂ x (T x)).re) ?_ ?_
  · exact isClosed_le continuous_const
      (Complex.continuous_re.comp (continuous_id.inner T.continuous))
  · intro I _ w c
    have h1 (a b : Future N) :
        inner ℂ (S.v a) (T (S.v b)) = M (reflect a ++ advance 1 b) := by
      simpa only [pow_one] using shift_inner S T ht a b 1
    rw [map_sum, sum_inner]
    simp only [inner_sum, map_smul]
    -- Extract the conjugated coefficient first to match the order in ReflectionPositive.
    simp only [inner_smul_left]
    simp only [inner_smul_right, h1, ← mul_assoc]
    exact hp I w c

/-- A simultaneous coordinate substitution on words commutes with the time shift. -/
theorem shift_commute [CompleteSpace H] (S : WordSpace M H) (T : H →L[ℂ] H)
    (ht : ∀ w, T (S.v w) = S.v (forward w)) (U : H ≃ₗᵢ[ℂ] H) (g : SpinMatrix N)
    (ha : ∀ w, U (S.v w) = rotateWord g w S.v) : ∀ x, U (T x) = T (U x) := by
  refine of_word_combinations S (P := fun x => U (T x) = T (U x)) ?_ ?_
  · exact isClosed_eq (U.continuous.comp T.continuous) (T.continuous.comp U.continuous)
  · intro I _ w c
    simp only [map_sum, map_smul]
    refine sum_congr rfl fun i _ => ?_
    rw [ht, ha, ha, shift_rotate T g (w i) S.v S.v ht]

end Spin
