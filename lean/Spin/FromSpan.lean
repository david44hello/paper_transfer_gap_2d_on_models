-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Spin.Imports
public import Spin.Plane
public import Spin.Centered
public import Spin.Dyadic
public import Spin.Sector
@[expose] public section
noncomputable section
open Filter Topology Finset
namespace Spin

variable {N : ℕ} {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- A reflected time `-a` and an advanced time `b + n` are separated by `n + a + b`.
The covariance bound therefore has a prefactor independent of the shift. -/
private lemma reflected_cov_bound {M : Moments N} {o : Fin N} {r : ℝ}
    (hr : 0 < r) (hu : r ≤ 1) (hc : CovBound M o) (ht : TimeBound M o r)
    (w z : Future N) (n : ℕ) :
    ‖M (reflect w ++ advance n z) - M (reflect w) * M (advance n z)‖ ≤
      budget (w.length + z.length) * r ^ n := by
  have hpq : ∀ p ∈ reflect w, ∀ q ∈ advance n z, ‖M [(p.1,o),(q.1,o)]‖ ≤ r ^ n := by
    intro p hp q hq
    obtain ⟨a, _, rfl⟩ := List.mem_map.mp hp
    obtain ⟨b, _, rfl⟩ := List.mem_map.mp hq
    refine (ht _ _ (n + a.1.1 + b.1.1) ?_).trans (pow_le_pow_of_le_one hr.le hu (by omega))
    simp only [Nat.cast_add]
    ring
  simpa only [reflect, advance, List.length_map] using
    hc (reflect w) (advance n z) (r ^ n) (pow_nonneg hr.le n) hpq

/-- Exponential decay on centered monomials bounds the transfer norm on the whole
orthogonal complement of the constants. -/
theorem full_upper (e : H) (v : Future N → H) (M : Moments N) (T : H →L[ℂ] H)
    (he : T e = e) (hn : inner ℂ e e = 1) (hs : ∀ x y, inner ℂ (T x) y = inner ℂ x (T y))
    (hb : ∀ w z n, inner ℂ (v w) ((T ^ n) (v z)) = M (reflect w ++ advance n z))
    (h0 : v [] = e) (hd : Dense ((Submodule.span ℂ (Set.range v)) : Set H))
    (o : Fin N) (r : ℝ) (hr : 0 < r) (hu : r ≤ 1) (hc : CovBound M o) (ht : TimeBound M o r) :
    sectorNorm T (perp e) ≤ r := by
  refine sector_dense T _ _ (dense_center e v hd) r hr.le ?_
  intro x hx
  suffices h : ∃ C : ℝ, 0 ≤ C ∧ ∀ n : ℕ, ‖inner ℂ x ((T ^ n) x)‖ ≤ C * r ^ n by
    obtain ⟨C, hC, hbound⟩ := h
    exact norm_decay T hs x C r hr hC hbound
  refine span_moment T (Set.range fun w => center e (v w)) r hr.le ?_ x hx
  rintro _ ⟨w, rfl⟩ _ ⟨z, rfl⟩
  refine ⟨budget (w.length + z.length), by unfold budget; positivity, ?_⟩
  intro n
  -- Evaluate each one-word moment by inserting the empty word on the other side.
  have hw : inner ℂ (v w) e = M (reflect w) := by
    simpa [advance, h0] using hb w [] 0
  have hfix : inner ℂ e ((T ^ n) (v z)) = inner ℂ e (v z) := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [pow_succ']
      change inner ℂ e (T ((T ^ n) (v z))) = _
      rw [← hs, he, ih]
  have hz : inner ℂ e (v z) = M (advance n z) := by
    simpa only [reflect, List.map_nil, List.nil_append, h0, hfix] using hb [] z n
  rw [center_inner T e he hn hs, hb, hw, hz]
  exact reflected_cov_bound hr hu hc ht w z n

end Spin
