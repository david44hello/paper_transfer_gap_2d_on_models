-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Spin.Imports
public import Spin.Plane
@[expose] public section
noncomputable section
open Filter Topology Finset
namespace Spin

/-- Group the four slots by spatial position before applying the covariance bound. -/
private lemma pair_four_bound {N : ℕ} {M : Moments N} {o : Fin N} {r : ℝ}
    (hr : 0 ≤ r) (hc : CovBound M o) (hb : SpaceBound M o r)
    (hp : ∀ A B : Word N, A.Perm B → M A = M B) (h R : ℕ) (i j : Fin N) :
    ‖M (reflect (pairWord R i) ++ advance h (pairWord R j)) -
      M [((0,0),i),((h,0),j)] * M [((0,R),i),((h,R),j)]‖ ≤ budget 4 * r ^ R := by
  let col (u : ℤ) : Word N := [((0,u),i),((h,u),j)]
  have hperm : M (reflect (pairWord R i) ++ advance h (pairWord R j)) =
      M (col 0 ++ col R) := by
    apply hp
    simp only [reflect, advance, pairWord, List.map_cons, List.map_nil, Nat.cast_zero,
      neg_zero, zero_add]
    exact List.Perm.cons _ (List.Perm.swap _ _ _)
  rw [hperm]
  refine hc (col 0) (col R) (r ^ R) (pow_nonneg hr R) ?_
  intro p h₁ q h₂
  apply hb p.1 q.1 R
  simp [col] at h₁ h₂
  rcases h₁ with rfl | rfl <;> rcases h₂ with rfl | rfl <;> simp

/-- At fixed time separation the invariant probe converges to the diagonal sum. -/
theorem pair_limit {N : ℕ} (M : Moments N) (o : Fin N) (r : ℝ) (hr : 0 < r) (hu : r < 1)
    (hc : CovBound M o) (hb : SpaceBound M o r)
    (hp : ∀ A B : Word N, A.Perm B → M A = M B)
    (hi : ∀ (p q : Site) (i j : Fin N), M [(p,i),(q,j)] = if i = j then M [(p,o),(q,o)] else 0)
    (ha : ∀ (u : ℤ) (h : ℕ), M [((0,u),o),((h,u),o)] = (axial M o h : ℂ))
    (h : ℕ) : Tendsto (fun R => pairCov M R h) atTop (𝓝 ((N : ℂ) * (axial M o h : ℂ) ^ 2)) := by
  have hpow := tendsto_pow_atTop_nhds_zero_of_lt_one hr.le hu
  have herr : Tendsto (fun R : ℕ => budget 4 * r ^ R + r ^ R * r ^ R) atTop (𝓝 0) := by
    simpa only [mul_zero, add_zero] using (hpow.const_mul (budget 4)).add (hpow.mul hpow)
  have hsum : (∑ i : Fin N, ∑ j : Fin N, if i = j then (axial M o h : ℂ) ^ 2 else 0) =
      (N : ℂ) * (axial M o h : ℂ) ^ 2 := by simp
  unfold pairCov
  rw [← hsum]
  refine tendsto_finsetSum _ fun i _ => tendsto_finsetSum _ fun j _ => ?_
  apply tendsto_iff_norm_sub_tendsto_zero.mpr
  refine squeeze_zero (fun _ => norm_nonneg _) ?_ herr
  intro R
  rw [sub_right_comm]
  refine (norm_sub_le _ _).trans (add_le_add ?_ ?_)
  · have hcol (u : ℤ) : M [((0,u),i),((h,u),j)] =
        if i = j then (axial M o h : ℂ) else 0 := by
      rw [hi, ha]
    have hfour := pair_four_bound hr.le hc hb hp h R i j
    rw [hcol 0, hcol R] at hfour
    by_cases hij : i = j <;> simpa [hij, sq] using hfour
  · have hrow (t : ℤ) (a : Fin N) : ‖M [((t,0),a),((t,R),a)]‖ ≤ r ^ R := by
      rw [hi, ite_eq_left rfl]
      exact hb (t,0) (t,R) R (by simp)
    rw [norm_mul]
    simpa [reflect, advance, pairWord] using
      mul_le_mul (hrow 0 i) (hrow h j) (norm_nonneg _) (pow_nonneg hr.le R)

end Spin
