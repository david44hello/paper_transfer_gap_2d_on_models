-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Spin.Definitions
public import Spin.Imports
@[expose] public section
noncomputable section
open Filter Topology Finset
namespace Spin

def budget (n : ℕ) : ℝ := 64^n * n.factorial

variable {ι : Type} [DecidableEq ι]

namespace Walsh

/- X is the subset of labels with negative sign. Summing over all X cancels
the factor (1/2)^|K| from the top monomial, so all sums are unnormalized. -/
private def eps (X : Finset ι) (i : ι) : ℝ := if i ∈ X then -1 else 1

private def chi (S X : Finset ι) : ℝ := ∏ i ∈ S, eps X i

private def point (X : Finset ι) (i : ι) : ℝ := (1 / 2) * eps X i

private lemma point_prod (S X : Finset ι) :
    (∏ i ∈ S, point X i) = (1 / 2 : ℝ) ^ S.card * chi S X := by
  simp only [point, prod_mul_distrib, prod_const, chi]

private lemma chi_abs (S X : Finset ι) : |chi S X| = 1 := by
  rw [chi, abs_prod]
  apply prod_eq_one
  intro i _
  unfold eps
  split <;> norm_num

private lemma chi_mul_self (S X : Finset ι) : chi S X * chi S X = 1 := by
  rw [← abs_mul_self, abs_mul, chi_abs, one_mul]

private lemma chi_comm (S X : Finset ι) : chi S X = chi X S := by
  unfold chi eps
  rw [prod_ite_mem S X (fun _ => (-1 : ℝ)), prod_ite_mem X S (fun _ => (-1 : ℝ)),
    inter_comm]

private lemma chi_compl {K S : Finset ι} (hS : S ⊆ K) (X : Finset ι) :
    chi K X * chi S X = chi (K \ S) X := by
  have h : chi (K \ S) X * chi S X = chi K X := prod_sdiff hS
  rw [← h, mul_assoc, chi_mul_self, mul_one]

/-- The product expansion has a zero factor at any label on which S and T differ. -/
private lemma orthogonal {K S T : Finset ι} (hS : S ⊆ K) (hT : T ⊆ K) (hne : S ≠ T) :
    (∑ X ∈ K.powerset, chi S X * chi T X) = 0 := by
  calc
    _ = ∏ i ∈ K, (1 + eps S i * eps T i) := by
      rw [prod_one_add]
      apply sum_congr rfl
      intro X _
      rw [chi_comm S, chi_comm T, prod_mul_distrib]
      rfl
    _ = 0 := by
      by_contra h
      apply hne
      ext i
      constructor
      · intro hi
        by_contra hj
        exact prod_ne_zero_iff.mp h i (hS hi) (by simp [eps, hi, hj])
      · intro hi
        by_contra hj
        exact prod_ne_zero_iff.mp h i (hT hi) (by simp [eps, hi, hj])

/-- A single character extracts the corresponding coefficient at radius one half. -/
private lemma extract {K S : Finset ι} (hS : S ⊆ K) (g : Finset ι → ℝ) :
    (∑ X ∈ K.powerset, chi S X * evalSub K g (point X)) =
      (2 : ℝ) ^ (K.card - S.card) * g S := by
  calc
    _ = ∑ T ∈ K.powerset, (g T * (1 / 2 : ℝ) ^ T.card) *
        ∑ X ∈ K.powerset, chi S X * chi T X := by
      simp only [evalSub, point_prod, mul_sum]
      rw [sum_comm]
      refine sum_congr rfl fun T _ => sum_congr rfl fun X _ => ?_
      ring
    _ = _ := by
      rw [sum_eq_single_of_mem S (mem_powerset.mpr hS)]
      · simp only [chi_mul_self, sum_const, nsmul_eq_mul, card_powerset,
          Nat.cast_pow, Nat.cast_ofNat, mul_one]
        rw [pow_sub₀ _ (by norm_num : (2 : ℝ) ≠ 0) (card_le_card hS), one_div, inv_pow]
        ring
      · intro T hT hne
        rw [orthogonal hS (mem_powerset.mp hT) hne.symm, mul_zero]

private def weight (K : Finset ι) (σ : ℝ) (X : Finset ι) : ℝ :=
  1 + σ * chi K X

private lemma weight_nonneg (K : Finset ι) {σ : ℝ} (hσ : |σ| = 1) (X : Finset ι) :
    0 ≤ weight K σ X := by
  have h : |σ * chi K X| ≤ 1 := by rw [abs_mul, chi_abs, hσ, one_mul]
  unfold weight
  linarith only [(abs_le.mp h).1]

/-- Multiplication by the full character exchanges S and its complement.
The powers of two cancel exactly on the complementary term. -/
private lemma moment {K S : Finset ι} (hS : S ⊆ K) (σ : ℝ) (g : Finset ι → ℝ) :
    (∑ X ∈ K.powerset, weight K σ X * (∏ i ∈ S, point X i) * evalSub K g (point X)) =
      (1 / 2 : ℝ) ^ S.card * 2 ^ (K.card - S.card) * g S + σ * g (K \ S) := by
  calc
    _ = (1 / 2 : ℝ) ^ S.card *
        ((∑ X ∈ K.powerset, chi S X * evalSub K g (point X)) +
          σ * ∑ X ∈ K.powerset, chi (K \ S) X * evalSub K g (point X)) := by
      rw [mul_sum, ← sum_add_distrib, mul_sum]
      apply sum_congr rfl
      intro X _
      rw [point_prod, weight, ← chi_compl hS]
      ring
    _ = _ := by
      rw [extract hS, extract (sdiff_subset : K \ S ⊆ K), card_sdiff_of_subset hS,
        Nat.sub_sub_self (card_le_card hS)]
      have hpow : (1 / 2 : ℝ) ^ S.card * 2 ^ S.card = 1 := by
        rw [← mul_pow]
        norm_num
      linear_combination (σ * g (K \ S)) * hpow

private lemma moment_bound {K S : Finset ι} (hS : S ⊆ K) {σ : ℝ} (hσ : |σ| = 1)
    (g : Finset ι → ℝ) (hg : ∀ T ⊆ K, |g T| ≤ 1) :
    |∑ X ∈ K.powerset, weight K σ X * (∏ i ∈ S, point X i) * evalSub K g (point X)| ≤
      1 + (2 : ℝ) ^ (K.card - S.card) := by
  rw [moment hS]
  refine (abs_add_le ..).trans ?_
  rw [abs_mul, abs_of_nonneg (by positivity : 0 ≤
    (1 / 2 : ℝ) ^ S.card * 2 ^ (K.card - S.card)), abs_mul, hσ, one_mul, add_comm 1]
  refine add_le_add ?_ (hg _ sdiff_subset)
  calc
    _ ≤ 1 * (2 : ℝ) ^ (K.card - S.card) * 1 := by
      exact mul_le_mul (mul_le_mul_of_nonneg_right
        (pow_le_one₀ (by norm_num) (by norm_num)) (by positivity))
        (hg S hS) (abs_nonneg _) (by positivity)
    _ = _ := by rw [one_mul, mul_one]

/-- Bound one product on the right of the polynomial inequality. -/
private lemma product_bound (K : Finset ι) (t : ℝ) {σ : ℝ} (hσ : |σ| = 1)
    (f g : Finset ι → ℝ)
    (hf : ∀ S, S ⊆ K → |f S| ≤ budget (min (S.card + 2) (K.card + 1)) * t)
    (hg : ∀ S, S ⊆ K → |g S| ≤ 1) :
    (∑ X ∈ K.powerset, weight K σ X * (evalSub K f (point X) * evalSub K g (point X))) ≤
      (∑ S ∈ K.powerset, (1 + 2 ^ (K.card - S.card) : ℝ) *
        budget (min (S.card + 2) (K.card + 1))) * t := by
  calc
    _ = ∑ S ∈ K.powerset, f S *
        ∑ X ∈ K.powerset, weight K σ X * (∏ i ∈ S, point X i) * evalSub K g (point X) := by
      have expand_f (X : Finset ι) : evalSub K f (point X) =
          ∑ S ∈ K.powerset, f S * ∏ i ∈ S, point X i := rfl
      simp only [expand_f, sum_mul, mul_sum]
      rw [sum_comm]
      refine sum_congr rfl fun S _ => sum_congr rfl fun X _ => ?_
      ring
    _ ≤ _ := by
      rw [sum_mul]
      apply sum_le_sum
      intro S hS
      have hs := mem_powerset.mp hS
      refine (le_abs_self _).trans ?_
      rw [abs_mul, mul_assoc (1 + _), mul_comm (1 + _)]
      exact mul_le_mul (hf S hs) (moment_bound hs hσ g hg)
        (abs_nonneg _) ((abs_nonneg _).trans (hf S hs))

/-- The contribution from the constant coefficient is |d|. Since K is nonempty,
the remaining term can cost at most |d|/2. -/
private lemma left_bound (K : Finset ι) (hk : 0 < K.card) (d σ : ℝ) (hd : d * σ = |d|)
    (p : Finset ι → ℝ) (hp : p ∅ = 1) (hp1 : ∀ S ⊆ K, |p S| ≤ 1) :
    |d| / 2 ≤ ∑ X ∈ K.powerset, weight K σ X *
      (evalSub K p (point X) * d * (∏ i ∈ K, point X i)) := by
  have herr : |d * ((1 / 2 : ℝ) ^ K.card * p K)| ≤ |d| * (1 / 2) := by
    rw [abs_mul, abs_mul, abs_of_nonneg (by positivity : 0 ≤ (1 / 2 : ℝ) ^ K.card)]
    apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
    refine (mul_le_mul_of_nonneg_left (hp1 K (Subset.refl K)) (by positivity)).trans ?_
    rw [mul_one]
    exact pow_le_of_le_one (by norm_num) (by norm_num) hk.ne'
  calc
    _ ≤ d * ((1 / 2 : ℝ) ^ K.card * p K + σ) := by
      rw [mul_add, hd]
      linarith only [(abs_le.mp herr).1]
    _ = d * ∑ X ∈ K.powerset, weight K σ X * (∏ i ∈ K, point X i) *
        evalSub K p (point X) := by
      rw [moment (Subset.refl K)]
      simp [hp]
    _ = _ := by
      rw [mul_sum]
      refine sum_congr rfl fun X _ => ?_
      ring

end Walsh

open Walsh in
/-- Weighted sign averaging for the four products in the finite-graph estimate. -/
theorem sign_bound (K : Finset ι) (hk : 0 < K.card) (d t : ℝ) (ht : 0 ≤ t)
    (p : Finset ι → ℝ) (hp : p ∅ = 1) (hp1 : ∀ S ⊆ K, |p S| ≤ 1)
    (f g : Fin 4 → Finset ι → ℝ)
    (hf : ∀ i S, S ⊆ K → |f i S| ≤ budget (min (S.card + 2) (K.card + 1)) * t)
    (hg : ∀ i S, S ⊆ K → |g i S| ≤ 1)
    (hs : ∀ z, evalSub K p z * d * (∏ i ∈ K, z i) ≤ ∑ i, evalSub K (f i) z * evalSub K (g i) z)
    (hfac : (∑ S ∈ K.powerset, (1 + 2 ^ (K.card - S.card) : ℝ) *
      budget (min (S.card + 2) (K.card + 1))) ≤ budget (K.card + 2) / 8) :
    |d| ≤ budget (K.card + 2) * t := by
  obtain ⟨σ, hσ, hd⟩ : ∃ σ : ℝ, |σ| = 1 ∧ d * σ = |d| := by
    rcases le_total 0 d with h | h
    · exact ⟨1, abs_one, by rw [mul_one, abs_of_nonneg h]⟩
    · exact ⟨-1, by norm_num, by rw [mul_neg_one, abs_of_nonpos h]⟩
  have h : |d| / 2 ≤ 4 * (budget (K.card + 2) / 8 * t) := by
    calc
      _ ≤ _ := left_bound K hk d σ hd p hp hp1
      _ ≤ ∑ X ∈ K.powerset, weight K σ X *
          ∑ i, evalSub K (f i) (point X) * evalSub K (g i) (point X) := by
        exact sum_le_sum fun X _ =>
          mul_le_mul_of_nonneg_left (hs (point X)) (weight_nonneg K hσ X)
      _ = ∑ i, ∑ X ∈ K.powerset, weight K σ X *
          (evalSub K (f i) (point X) * evalSub K (g i) (point X)) := by
        simp only [mul_sum]
        rw [sum_comm]
      _ ≤ ∑ _i : Fin 4, budget (K.card + 2) / 8 * t := by
        exact sum_le_sum fun i _ =>
          (product_bound K t hσ (f i) (g i) (hf i) (hg i)).trans
            (mul_le_mul_of_nonneg_right hfac ht)
      _ = _ := by simp
  linarith only [h]

end Spin
end
