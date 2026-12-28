-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Mathlib.Algebra.BigOperators.Group.Finset.Powerset
public import Spin.Walsh
@[expose] public section
noncomputable section
open Filter Topology Finset
namespace Spin

variable {ι : Type} [DecidableEq ι]

private lemma cmp_budget_nonneg (n : ℕ) : 0 ≤ budget n := by
  unfold budget
  positivity

private lemma cmp_budget_mono : Monotone budget := by
  intro i j hij
  unfold budget
  exact mul_le_mul (pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 64) hij)
    (Nat.cast_le.mpr (Nat.factorial_le hij)) (by positivity) (by positivity)

private lemma cmp_partition {L R S : Finset ι} (hS : S ⊆ L ∪ R) :
    (S ∩ L) ∪ (S ∩ R) = S := by
  rw [← inter_union_distrib_left, inter_eq_left.mpr hS]

private lemma cmp_recover {L R U V : Finset ι} (hd : Disjoint L R)
    (hU : U ⊆ L) (hV : V ⊆ R) :
    (U ∪ V) ∩ L = U ∧ (U ∪ V) ∩ R = V := by
  have hVL : Disjoint V L := hd.symm.mono_left hV
  have hUR : Disjoint U R := hd.mono_left hU
  simp only [union_inter_distrib_right, inter_eq_left.mpr hU, inter_eq_left.mpr hV,
    disjoint_iff_inter_eq_empty.mp hVL, disjoint_iff_inter_eq_empty.mp hUR,
    union_empty, empty_union, and_self]

/-- The two restrictions of a subset index the Cartesian product of the powersets. -/
private lemma cmp_factor {L R : Finset ι} (hd : Disjoint L R)
    (u v : Finset ι → ℝ) (z : ι → ℝ) :
    evalSub (L ∪ R) (fun S => u (S ∩ L) * v (S ∩ R)) z =
      evalSub L u z * evalSub R v z := by
  unfold evalSub
  rw [sum_mul_sum, ← sum_product']
  refine sum_bij' (fun S _ => (S ∩ L, S ∩ R)) (fun p _ => p.1 ∪ p.2) ?_ ?_ ?_ ?_ ?_
  · exact fun S _ => mem_product.mpr
      ⟨mem_powerset.mpr inter_subset_right, mem_powerset.mpr inter_subset_right⟩
  · intro p hp
    obtain ⟨hU, hV⟩ := mem_product.mp hp
    exact mem_powerset.mpr (union_subset_union (mem_powerset.mp hU) (mem_powerset.mp hV))
  · exact fun S hS => cmp_partition (mem_powerset.mp hS)
  · intro p hp
    obtain ⟨hU, hV⟩ := mem_product.mp hp
    obtain ⟨h₁, h₂⟩ := cmp_recover hd (mem_powerset.mp hU) (mem_powerset.mp hV)
    exact Prod.ext h₁ h₂
  · intro S hS
    have hdis : Disjoint (S ∩ L) (S ∩ R) := hd.mono inter_subset_right inter_subset_right
    have hprod : (∏ i ∈ S, z i) = (∏ i ∈ S ∩ L, z i) * ∏ i ∈ S ∩ R, z i := by
      rw [← prod_union hdis, cmp_partition (mem_powerset.mp hS)]
    rw [hprod]
    exact mul_mul_mul_comm _ _ _ _

omit [DecidableEq ι] in
private lemma cmp_eval_sub (K : Finset ι) (u v : Finset ι → ℝ) (z : ι → ℝ) :
    evalSub K (fun S => u S - v S) z = evalSub K u z - evalSub K v z := by
  simp only [evalSub, sub_mul, sum_sub_distrib]

private lemma cmp_eval_top (K : Finset ι) (u : Finset ι → ℝ) (d : ℝ) (z : ι → ℝ) :
    evalSub K (fun S => u S + if S = K then d else 0) z =
      evalSub K u z + d * ∏ i ∈ K, z i := by
  simp [evalSub, add_mul, sum_add_distrib, ite_mul]

private def cmpCost (K S : Finset ι) (t : ℝ) : ℝ :=
  budget (min (S.card + 2) (K.card + 1)) * t

-- The numerical bound for the weighted sign average follows by splitting the
-- powerset at a new label. With the label, a weight grows by at most 64(k+2).
-- Without it, a weight at most doubles, except at the old full subset.
private lemma cmp_budget_succ (n : ℕ) :
    budget (n + 1) = 64 * (n + 1 : ℝ) * budget n := by
  simp only [budget, pow_succ, Nat.factorial_succ, Nat.cast_mul, Nat.cast_add, Nat.cast_one]
  ring

private def cmpWeight (k s : ℕ) : ℝ :=
  (1 + 2 ^ (k - s)) * budget (min (s + 2) (k + 1))

private lemma cmp_weight_shift (k s : ℕ) :
    cmpWeight (k + 1) (s + 1) ≤ 64 * (k + 2 : ℝ) * cmpWeight k s := by
  let n := min (s + 2) (k + 1)
  have he : min (s + 1 + 2) (k + 1 + 1) = n + 1 := by unfold n; omega
  have hn : (n : ℝ) ≤ k + 1 := by exact_mod_cast (min_le_right (s + 2) (k + 1))
  have hpos : 0 ≤ cmpWeight k s := mul_nonneg (by positivity) (cmp_budget_nonneg _)
  calc
    _ = 64 * (n + 1 : ℝ) * cmpWeight k s := by
      rw [cmpWeight, he, Nat.add_sub_add_right, cmp_budget_succ, cmpWeight]
      unfold n
      ring
    _ ≤ _ := mul_le_mul_of_nonneg_right (by linarith) hpos

private lemma cmp_weight_keep {K S : Finset ι} (hs : S ⊆ K) :
    cmpWeight (K.card + 1) S.card ≤ 2 * cmpWeight K.card S.card +
      if S = K then 3 * budget (K.card + 2) else 0 := by
  by_cases h : S = K
  · subst S
    have hpos : 0 ≤ cmpWeight K.card K.card :=
      mul_nonneg (by positivity) (cmp_budget_nonneg _)
    have he : cmpWeight (K.card + 1) K.card = 3 * budget (K.card + 2) := by
      rw [cmpWeight, show K.card + 1 - K.card = 1 by omega, min_self]
      ring
    rw [ite_eq_left rfl, he]
    linarith
  · have hl := card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨hs, h⟩)
    rw [ite_eq_right h, add_zero, cmpWeight, cmpWeight,
      min_eq_left (by omega : S.card + 2 ≤ K.card + 1 + 1),
      min_eq_left (by omega : S.card + 2 ≤ K.card + 1),
      show K.card + 1 - S.card = K.card - S.card + 1 by omega, pow_succ, ← mul_assoc]
    exact mul_le_mul_of_nonneg_right (by linarith) (cmp_budget_nonneg _)

private lemma cmp_weight_sum (K : Finset ι) :
    (∑ S ∈ K.powerset, cmpWeight K.card S.card) ≤ budget (K.card + 2) / 8 := by
  induction K using Finset.induction_on with
  | empty => norm_num [cmpWeight, budget, Nat.factorial]
  | @insert a K ha ih =>
    rw [card_insert_of_notMem ha, sum_powerset_insert ha, ← sum_add_distrib]
    let c : ℝ := 2 + 64 * (K.card + 2 : ℝ)
    calc
      _ ≤ ∑ S ∈ K.powerset, (c * cmpWeight K.card S.card +
            if S = K then 3 * budget (K.card + 2) else 0) := by
        refine sum_le_sum fun S hS => ?_
        have hs := mem_powerset.mp hS
        rw [card_insert_of_notMem (notMem_mono hs ha)]
        unfold c
        linarith only [cmp_weight_shift K.card S.card, cmp_weight_keep hs]
      _ = c * (∑ S ∈ K.powerset, cmpWeight K.card S.card) + 3 * budget (K.card + 2) := by
        rw [sum_add_distrib, ← mul_sum]
        simp
      _ ≤ c * (budget (K.card + 2) / 8) + 3 * budget (K.card + 2) :=
        add_le_add_left (mul_le_mul_of_nonneg_left ih (by unfold c; positivity)) _
      _ ≤ _ := by
        rw [show K.card + 1 + 2 = K.card + 2 + 1 by omega, cmp_budget_succ (K.card + 2)]
        push_cast
        unfold c
        linarith only [cmp_budget_nonneg (K.card + 2)]

/-- Apply the weighted sign estimate to the four products in the Rayleigh comparison.
The fourth difference is taken with its top coefficient removed. -/
private lemma cmp_four (K : Finset ι) (hk : 0 < K.card) (t : ℝ) (ht : 0 ≤ t)
    (p A B H p₀ A₀ B₀ H₀ : Finset ι → ℝ)
    (he : p ∅ = 1) (hp : ∀ S, |p S| ≤ 1) (hB : ∀ S, |B S| ≤ 1)
    (hA₀ : ∀ S, |A₀ S| ≤ 1) (hH₀ : ∀ S, |H₀ S| ≤ 1)
    (dp : ∀ S ⊆ K, |p S - p₀ S| ≤ cmpCost K S t)
    (dA : ∀ S ⊆ K, |A S - A₀ S| ≤ cmpCost K S t)
    (dB : ∀ S ⊆ K, |B S - B₀ S| ≤ cmpCost K S t)
    (dH : ∀ S ⊂ K, |H S - H₀ S| ≤ cmpCost K S t)
    (hr : ∀ z, evalSub K p z * evalSub K H z ≤ evalSub K A z * evalSub K B z)
    (hf : ∀ z, evalSub K A₀ z * evalSub K B₀ z = evalSub K p₀ z * evalSub K H₀ z) :
    |H K - H₀ K| ≤ budget (K.card + 2) * t := by
  let d := H K - H₀ K
  let f : Fin 4 → Finset ι → ℝ :=
    ![fun S => A S - A₀ S, fun S => B S - B₀ S, fun S => p₀ S - p S,
      fun S => H₀ S - H S + if S = K then d else 0]
  let g : Fin 4 → Finset ι → ℝ := ![B, A₀, H₀, p]
  apply_rules [sign_bound K hk d t ht p he (fun S _ => hp S) f g, cmp_weight_sum K]
  · intro i S hS
    fin_cases i
    · exact dA S hS
    · exact dB S hS
    · exact (abs_sub_comm _ _).le.trans (dp S hS)
    · change |H₀ S - H S + if S = K then d else 0| ≤ cmpCost K S t
      by_cases h : S = K
      · subst S
        rw [ite_eq_left rfl, show H₀ K - H K + d = 0 by unfold d; ring, abs_zero]
        exact mul_nonneg (cmp_budget_nonneg _) ht
      · rw [ite_eq_right h, add_zero, abs_sub_comm]
        exact dH S (Finset.ssubset_iff_subset_ne.mpr ⟨hS, h⟩)
  · intro i S _
    fin_cases i
    · exact hB S
    · exact hA₀ S
    · exact hH₀ S
    · exact hp S
  · intro z
    simp only [Fin.sum_univ_succ, univ_eq_empty, sum_empty, add_zero]
    change evalSub K p z * d * (∏ i ∈ K, z i) ≤
      evalSub K (fun S => A S - A₀ S) z * evalSub K B z +
      (evalSub K (fun S => B S - B₀ S) z * evalSub K A₀ z +
      (evalSub K (fun S => p₀ S - p S) z * evalSub K H₀ z +
      evalSub K (fun S => H₀ S - H S + if S = K then d else 0) z * evalSub K p z))
    rw [cmp_eval_top K (fun S => H₀ S - H S)]
    simp only [cmp_eval_sub]
    linarith only [hr z, hf z]

/-- Insert one distinguished label on each side. All four coefficient estimates
come from strictly smaller pairs of sets, even for a full-size restriction. -/
private lemma cmp_insert (L R : Finset ι) (a b : ι) (hd : Disjoint L R)
    (hk : 0 < (L ∪ R).card) (m : Finset ι → ℝ) (t : ℝ) (ht : 0 ≤ t)
    (he : m ∅ = 1) (hb : ∀ S, |m S| ≤ 1)
    (ih : ∀ X ⊆ insert a L, ∀ Y ⊆ insert b R, X.card + Y.card < (L ∪ R).card + 2 →
      |m (X ∪ Y) - m X * m Y| ≤ budget (X.card + Y.card) * t)
    (hr : ∀ z, evalSub (L ∪ R) m z * evalSub (L ∪ R) (fun S => m (insert a (insert b S))) z ≤
        evalSub (L ∪ R) (fun S => m (insert a S)) z *
        evalSub (L ∪ R) (fun S => m (insert b S)) z) :
    |m (insert a L ∪ insert b R) - m (insert a L) * m (insert b R)| ≤
      budget ((L ∪ R).card + 2) * t := by
  let K := L ∪ R
  have bound (S : Finset ι) (X : Finset ι) (hx : X ⊆ insert a L)
      (Y : Finset ι) (hy : Y ⊆ insert b R)
      (hs : X.card + Y.card ≤ S.card + 2) (hl : X.card + Y.card ≤ K.card + 1) :
      |m (X ∪ Y) - m X * m Y| ≤ cmpCost K S t :=
    (ih X hx Y hy (Nat.lt_succ_of_le hl)).trans
      (mul_le_mul_of_nonneg_right (cmp_budget_mono (le_min hs hl)) ht)
  have sizes (S : Finset ι) (hS : S ⊆ K) : (S ∩ L).card + (S ∩ R).card = S.card := by
    have hdis : Disjoint (S ∩ L) (S ∩ R) := hd.mono inter_subset_right inter_subset_right
    rw [← card_union_of_disjoint hdis, cmp_partition hS]
  have prodBound (U V : Finset ι) : |m U * m V| ≤ 1 := by
    rw [abs_mul]
    exact (mul_le_of_le_one_left (abs_nonneg _) (hb U)).trans (hb V)
  let u := fun U => m (insert a U)
  let v := fun V => m (insert b V)
  let sep := fun (f g : Finset ι → ℝ) S => f (S ∩ L) * g (S ∩ R)
  have top : sep u v K = m (insert a L) * m (insert b R) := by
    dsimp [sep, u, v, K]
    rw [inter_eq_right.mpr subset_union_left, inter_eq_right.mpr subset_union_right]
  rw [insert_union, union_insert, ← top]
  refine cmp_four K hk t ht m u v (fun S => m (insert a (insert b S)))
    (sep m m) (sep u m) (sep m v) (sep u v) he hb (fun _ => hb _)
    (fun _ => prodBound _ _) (fun _ => prodBound _ _) ?_ ?_ ?_ ?_ hr ?_
  · intro S hS
    have hs := sizes S hS
    have hk' := card_le_card hS
    have h := bound S (S ∩ L) (inter_subset_right.trans (subset_insert _ _))
      (S ∩ R) (inter_subset_right.trans (subset_insert _ _)) (by omega) (by omega)
    rw [cmp_partition hS] at h
    exact h
  · intro S hS
    have hs := sizes S hS
    have hk' := card_le_card hS
    have h₁ := card_insert_le a (S ∩ L)
    have h := bound S (insert a (S ∩ L)) (insert_subset_insert _ inter_subset_right)
      (S ∩ R) (inter_subset_right.trans (subset_insert _ _)) (by omega) (by omega)
    rw [insert_union, cmp_partition hS] at h
    exact h
  · intro S hS
    have hs := sizes S hS
    have hk' := card_le_card hS
    have h₂ := card_insert_le b (S ∩ R)
    have h := bound S (S ∩ L) (inter_subset_right.trans (subset_insert _ _))
      (insert b (S ∩ R)) (insert_subset_insert _ inter_subset_right) (by omega) (by omega)
    rw [union_insert, cmp_partition hS] at h
    exact h
  · intro S hS
    have hs := sizes S hS.1
    have hk' := card_lt_card hS
    have h₁ := card_insert_le a (S ∩ L)
    have h₂ := card_insert_le b (S ∩ R)
    have h := bound S (insert a (S ∩ L)) (insert_subset_insert _ inter_subset_right)
      (insert b (S ∩ R)) (insert_subset_insert _ inter_subset_right) (by omega) (by omega)
    rw [insert_union, union_insert, cmp_partition hS.1] at h
    exact h
  · intro z
    dsimp only [sep, K]
    rw [cmp_factor hd u m, cmp_factor hd m v, cmp_factor hd m m, cmp_factor hd u v]
    ring

/-- Coefficient comparison from the pair estimates and the real Rayleigh inequalities. -/
theorem compare_coeff (I J : Finset ι) (hd : Disjoint I J) (m : Finset ι → ℝ) (t : ℝ) (ht : 0 ≤ t)
    (he : m ∅ = 1) (hb : ∀ S, |m S| ≤ 1)
    (hp : ∀ a ∈ I, ∀ b ∈ J, |m {a,b} - m {a} * m {b}| ≤ 2 * t)
    (hr : ∀ (K : Finset ι) (a b : ι), a ∉ K → b ∉ K → a ≠ b → ∀ z,
       evalSub K m z * evalSub K (fun S => m (insert a (insert b S))) z ≤
         evalSub K (fun S => m (insert a S)) z * evalSub K (fun S => m (insert b S)) z) :
    |m (I ∪ J) - m I * m J| ≤ budget (I.card + J.card) * t := by
  generalize hn : I.card + J.card = n
  induction n using Nat.strong_induction_on generalizing I J
  rename_i n ih
  have hzero : 0 ≤ budget n * t := mul_nonneg (cmp_budget_nonneg _) ht
  obtain rfl | hI := I.eq_empty_or_nonempty
  · simpa only [empty_union, he, one_mul, sub_self, abs_zero] using hzero
  obtain rfl | hJ := J.eq_empty_or_nonempty
  · simpa only [union_empty, he, mul_one, sub_self, abs_zero] using hzero
  obtain ⟨L, a, ha, hL⟩ := hI.exists_cons_eq
  obtain ⟨R, b, hb', hR⟩ := hJ.exists_cons_eq
  rw [cons_eq_insert] at hL hR
  subst I J
  obtain ⟨ha', hd'⟩ := disjoint_insert_left.mp hd
  obtain ⟨hbL, hLR⟩ := disjoint_insert_right.mp hd'
  have hab : a ≠ b := fun h => ha' (mem_insert.mpr (Or.inl h))
  have haR : a ∉ R := fun h => ha' (mem_insert_of_mem h)
  have hsize : n = (L ∪ R).card + 2 := by
    rw [← hn, card_insert_of_notMem ha, card_insert_of_notMem hb', card_union_of_disjoint hLR]
    omega
  rw [hsize]
  by_cases hk : 0 < (L ∪ R).card
  · refine cmp_insert L R a b hLR hk m t ht he hb ?_
      (hr _ a b (by simp [ha, haR]) (by simp [hbL, hb']) hab)
    intro X hX Y hY hlt
    refine ih (X.card + Y.card) (by rwa [hsize]) X Y (hd.mono hX hY) ?_ rfl
    exact fun i hi j hj => hp i (hX hi) j (hY hj)
  · have hLR0 : L ∪ R = ∅ := card_eq_zero.mp (Nat.eq_zero_of_not_pos hk)
    obtain ⟨rfl, rfl⟩ := Finset.union_eq_empty.mp hLR0
    have hp' := hp a (mem_insert_self _ _) b (mem_insert_self _ _)
    have htwo : (2 : ℝ) ≤ budget 2 := by norm_num [budget, Nat.factorial]
    rw [insert_union, union_insert, union_empty, card_empty, zero_add]
    exact hp'.trans (mul_le_mul_of_nonneg_right htwo ht)

end Spin
end
