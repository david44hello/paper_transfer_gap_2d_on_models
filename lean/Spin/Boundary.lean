-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Spin.Imports
public import Spin.Free
@[expose] public section
noncomputable section
open Filter Topology Finset
namespace Spin

private lemma square_card (n d : ℕ) : (square n d).card = (n - 2 * d)^2 := by
  have h : ((n : ℤ) - d - d).toNat = n - 2 * d := by omega
  rw [square, card_product, Int.card_Ico, h, sq]

private lemma square_card_zero (n : ℕ) : (square n 0).card = n^2 := by
  simp [square_card]

private lemma square_subset_outer (n d : ℕ) : square n d ⊆ square n 0 := by
  intro p hp
  simp only [square, mem_product, mem_Ico] at hp ⊢
  omega

/-- The same estimate applies to any set of n² sites containing the interior.
The truncated side length also covers the case of an empty interior. -/
private lemma boundary_fraction {n d : ℕ} (hn : 0 < n) {s : Finset Site}
    (hs : s.card = n^2) (hi : square n d ⊆ s) :
    ((s \ square n d).card : ℝ) / (n : ℝ)^2 ≤ 4 * d / n := by
  have hc := card_sdiff_add_card_eq_card hi
  rw [hs, square_card] at hc
  have harea : ((s \ square n d).card : ℝ) + ((n - 2 * d : ℕ) : ℝ)^2 = (n : ℝ)^2 := by
    exact_mod_cast hc
  have hside : (n : ℝ) ≤ ((n - 2 * d : ℕ) : ℝ) + 2 * d := by
    exact_mod_cast (show n ≤ (n - 2 * d) + 2 * d by omega)
  have hb : ((s \ square n d).card : ℝ) ≤ 4 * d * n := by
    nlinarith only [harea, sq_nonneg ((n : ℝ) - ((n - 2 * d : ℕ) : ℝ)),
      mul_le_mul_of_nonneg_right hside (Nat.cast_nonneg n)]
  calc
    _ ≤ 4 * d * n / (n : ℝ)^2 := div_le_div_of_nonneg_right hb (sq_nonneg _)
    _ = _ := by rw [sq, mul_div_mul_right _ _ (by positivity : (n : ℝ) ≠ 0)]

/-- Removing all sites outside the common interior costs a vanishing error
when both sums are normalized by the area of the full square. -/
private lemma boundary_limit (f : ℕ → Site → ℝ) (C : ℝ) (hC : 0 ≤ C)
    (hf : ∀ n p, |f n p| ≤ C) (d : ℕ) (s : ℕ → Finset Site)
    (hs : ∀ n, (s n).card = n^2) (hi : ∀ n, square n d ⊆ s n) :
    Tendsto (fun n => (∑ p ∈ s n, f n p) / (n : ℝ)^2 -
      (∑ p ∈ square n d, f n p) / (n : ℝ)^2) atTop (𝓝 0) := by
  refine squeeze_zero_norm' ?_ (tendsto_const_div_atTop_nhds_zero_nat (4 * d * C : ℝ))
  filter_upwards [eventually_gt_atTop 0] with n hn
  rw [Real.norm_eq_abs, ← sub_div, ← sum_sdiff_eq_sub (hi n), abs_div,
    abs_of_nonneg (sq_nonneg (n : ℝ))]
  have hsum : |∑ p ∈ s n \ square n d, f n p| ≤ ((s n \ square n d).card : ℝ) * C := by
    refine (abs_sum_le_sum_abs _ _).trans ?_
    simpa only [nsmul_eq_mul] using
      sum_le_card_nsmul (s n \ square n d) (fun p => |f n p|) C (fun p _ => hf n p)
  calc
    _ ≤ ((s n \ square n d).card : ℝ) * C / (n : ℝ)^2 :=
      div_le_div_of_nonneg_right hsum (sq_nonneg _)
    _ = ((s n \ square n d).card : ℝ) / (n : ℝ)^2 * C := (div_mul_eq_mul_div ..).symm
    _ ≤ 4 * d / (n : ℝ) * C := mul_le_mul_of_nonneg_right (boundary_fraction hn (hs n) (hi n)) hC
    _ = _ := div_mul_eq_mul_div ..

/-- A fixed translation changes the square mean by a quantity tending to zero. -/
theorem square_shift (f : ℕ → Site → ℝ) (C : ℝ) (hC : 0 ≤ C)
    (hf : ∀ n p, |f n p| ≤ C) (u : Site) :
    Tendsto (fun n => squareMean n (fun p => f n (p + u)) - squareMean n (f n)) atTop (𝓝 0) := by
  let d := u.1.natAbs + u.2.natAbs
  let τ : Site ↪ Site := ⟨fun p => p + u, fun _ _ h => add_right_cancel h⟩
  have hi : ∀ n, square n d ⊆ (square n 0).map τ := by
    intro n p hp
    refine mem_map.mpr ⟨p - u, ?_, sub_add_cancel p u⟩
    simp only [square, mem_product, mem_Ico, Prod.fst_sub, Prod.snd_sub, d] at hp ⊢
    omega
  have ht := boundary_limit f C hC hf d (fun n => (square n 0).map τ)
    (fun n => by rw [card_map, square_card_zero]) hi
  have ho := boundary_limit f C hC hf d (fun n => square n 0)
    square_card_zero (fun n => square_subset_outer n d)
  have hτ (p : Site) : τ p = p + u := rfl
  simpa only [sum_map, hτ, sub_sub_sub_cancel_right, sub_zero, squareMean] using ht.sub ho

/-- A bounded error supported in a fixed boundary layer has vanishing square mean. -/
theorem square_error (f : ℕ → Site → ℝ) (C : ℝ) (hC : 0 ≤ C)
    (hf : ∀ n p, |f n p| ≤ C) (d : ℕ)
    (hz : ∀ n p, p ∈ square n d → f n p = 0) :
    Tendsto (fun n => squareMean n (f n)) atTop (𝓝 0) := by
  have h := boundary_limit f C hC hf d (fun n => square n 0)
    square_card_zero (fun n => square_subset_outer n d)
  have hz' (n : ℕ) : ∑ p ∈ square n d, f n p = 0 := sum_eq_zero (hz n)
  simpa only [hz', zero_div, sub_zero, squareMean] using h

/-- The positive excess over the interior bound is confined to the boundary. -/
theorem square_upper (f : ℕ → Site → ℝ) (C : ℝ) (hC : 0 ≤ C)
    (hf : ∀ n p, |f n p| ≤ C) (d : ℕ) (b : ℝ)
    (hz : ∀ n p, p ∈ square n d → f n p ≤ b) :
    ∃ e : ℕ → ℝ, Tendsto e atTop (𝓝 0) ∧ ∀ n : ℕ, 0 < n → squareMean n (f n) ≤ b + e n := by
  let g : ℕ → Site → ℝ := fun n p => max (f n p - b) 0
  have hg : ∀ n p, |g n p| ≤ C + |b| := by
    intro n p
    rw [abs_of_nonneg (show 0 ≤ g n p from le_max_right _ _)]
    unfold g
    refine max_le ?_ (by positivity)
    rw [sub_eq_add_neg]
    exact add_le_add ((le_abs_self _).trans (hf n p)) (neg_le_abs b)
  have hg0 : ∀ n p, p ∈ square n d → g n p = 0 :=
    fun n p hp => max_eq_right (sub_nonpos.mpr (hz n p hp))
  refine ⟨fun n => squareMean n (g n), square_error g (C + |b|) (by positivity) hg d hg0, ?_⟩
  intro n hn
  have hsum : (∑ p ∈ square n 0, f n p) ≤ ∑ p ∈ square n 0, (b + g n p) := by
    exact sum_le_sum fun p _ => sub_le_iff_le_add'.mp (le_max_left (f n p - b) 0)
  rw [sum_add_distrib, sum_const, nsmul_eq_mul, square_card_zero, Nat.cast_pow] at hsum
  unfold squareMean
  refine (div_le_div_of_nonneg_right hsum (sq_nonneg (n : ℝ))).trans ?_
  rw [add_div, mul_div_cancel_left₀ _ (by positivity : (n : ℝ)^2 ≠ 0)]

end Spin
