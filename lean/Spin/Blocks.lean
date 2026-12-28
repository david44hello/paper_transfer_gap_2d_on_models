-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Spin.Imports
public import Spin.Plane
public import Spin.Centered
@[expose] public section
noncomputable section
open Filter Topology Finset
namespace Spin

variable {N : ℕ} {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

/-- The centered scalar product of the two spins on the reflection slice. -/
def probe (e : H) (v : Future N → H) (R : ℕ) := ∑ i : Fin N, center e (v (pairWord R i))

theorem probe_perp [CompleteSpace H] (e : H) (v : Future N → H) (R : ℕ) (he : inner ℂ e e = 1) :
    probe e v R ∈ perp e := by
  exact (perp e).sum_mem fun i _ => center_mem e he (v (pairWord R i))

theorem probe_fixed [CompleteSpace H] (e : H) (v : Future N → H) (R : ℕ)
    (U : H ≃ₗᵢ[ℂ] H) (he : U e = e)
    (g : Fin N → Fin N → ℝ) (hg : ∀ j k, ∑ i, g i j * g i k = if j = k then 1 else 0)
    (ha : ∀ i, U (v (pairWord R i)) = ∑ j, ∑ k,
      ((g i j : ℂ) * g i k) • v [((0,0),j),((0,R),k)]) : U (probe e v R) = probe e v R := by
  -- Contract the two columns before centering. Only the diagonal words survive.
  have hfix : U (∑ i, v (pairWord R i)) = ∑ i, v (pairWord R i) := by
    simp only [map_sum, ha]
    rw [sum_comm]
    refine sum_congr rfl fun j _ => ?_
    rw [sum_comm]
    simp only [← sum_smul, ← Complex.ofReal_mul, ← Complex.ofReal_sum, hg]
    rw [sum_eq_single_of_mem j (mem_univ _)]
    · simp [pairWord]
    · intro k _ hk
      simp [Ne.symm hk]
  simp only [probe, center, sum_sub_distrib, ← sum_smul, map_sub, map_smul, he, hfix]

theorem probe_inner [CompleteSpace H] (e : H) (v : Future N → H) (M : Moments N) (T : H →L[ℂ] H)
    (he : T e = e) (hn : inner ℂ e e = 1) (hs : ∀ x y, inner ℂ (T x) y = inner ℂ x (T y))
    (hb : ∀ w z n, inner ℂ (v w) ((T ^ n) (v z)) = M (reflect w ++ advance n z))
    (h0 : v [] = e) (R n : ℕ) :
    inner ℂ (probe e v R) ((T ^ n) (probe e v R)) = pairCov M R n := by
  -- The empty word gives the two marginal moments in the covariance.
  have hleft (w : Future N) : inner ℂ (v w) e = M (reflect w) := by
    simpa [h0, advance] using hb w [] 0
  have hinv (x : H) : inner ℂ e ((T ^ n) x) = inner ℂ e x := by
    induction n with
    | zero => simp
    | succ n ih => rw [pow_succ', mul_apply_eq_comp, ← hs, he, ih]
  have hright (z : Future N) : inner ℂ e (v z) = M (advance n z) := by
    simpa [h0, hinv, reflect] using hb [] z n
  unfold probe pairCov
  rw [map_sum, sum_inner]
  refine sum_congr rfl fun i _ => ?_
  rw [inner_sum]
  refine sum_congr rfl fun j _ => ?_
  rw [center_inner T e he hn hs, hb, hleft, hright]

end Spin
