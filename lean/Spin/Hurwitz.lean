-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Spin.Definitions
public import Spin.Imports
@[expose] public section
noncomputable section
open Filter Topology Finset
namespace Spin

variable {ι : Type} [DecidableEq ι]

-- Interpolate between two assignments differing only at i.
private theorem poly_update_line (L : Finset ι) (m : Finset ι → ℂ) (z : ι → ℂ)
    (i : ι) (w t : ℂ) :
    poly L m (Function.update z i (z i + t * (w - z i))) =
      poly L m z + t * (poly L m (Function.update z i w) - poly L m z) := by
  unfold poly
  rw [← sum_sub_distrib, mul_sum, ← sum_add_distrib]
  refine sum_congr rfl fun S _ => ?_
  by_cases hi : i ∈ S
  · rw [prod_update_of_mem hi, prod_update_of_mem hi,
      prod_eq_mul_prod_sdiff_singleton_of_mem hi z]
    ring
  · simp only [prod_update_of_notMem hi, sub_self, mul_zero, add_zero]

-- At an interior zero, a nonconstant slice would give nearby zeros of the approximants.
private theorem zero_update_of_limit {L : Finset ι} {m : Finset ι → ℂ}
    {M : ℕ → Finset ι → ℂ}
    (hp : ∀ z, Tendsto (fun n => poly L (M n) z) atTop (𝓝 (poly L m z)))
    (hn : ∀ᶠ n in atTop, ∀ z : ι → ℂ, (∀ i ∈ L, 0 < (z i).im) → poly L (M n) z ≠ 0)
    {z : ι → ℂ} (hz : ∀ i ∈ L, 0 < (z i).im) (hzero : poly L m z = 0)
    {i : ι} (hi : i ∈ L) (w : ℂ) : poly L m (Function.update z i w) = 0 := by
  by_contra hw
  let A (n : ℕ) := poly L (M n) z
  let D (n : ℕ) := poly L (M n) (Function.update z i w) - A n
  have hA : Tendsto A atTop (𝓝 0) := by simpa only [hzero] using hp z
  have hD : Tendsto D atTop (𝓝 (poly L m (Function.update z i w))) := by
    simpa only [sub_zero] using (hp (Function.update z i w)).sub hA
  let t (n : ℕ) := -A n / D n
  have ht : Tendsto t atTop (𝓝 0) := by
    simpa only [neg_zero, zero_div] using! hA.neg.div hD hw
  have hroot : Tendsto (fun n => z i + t n * (w - z i)) atTop (𝓝 (z i)) := by
    simpa only [zero_mul, add_zero] using
      (tendsto_const_nhds (x := z i)).add (ht.mul (tendsto_const_nhds (x := w - z i)))
  have him := (Complex.continuous_im.continuousAt.tendsto.comp hroot).eventually_const_lt
    (hz i hi)
  obtain ⟨n, hn', hd, hr⟩ := (hn.and ((hD.eventually_ne hw).and him)).exists
  apply hn' (Function.update z i (z i + t n * (w - z i)))
  · intro j hj
    by_cases hji : j = i
    · subst j
      rw [Function.update_self]
      exact hr
    · rw [Function.update_of_ne hji]
      exact hz j hj
  · rw [poly_update_line]
    change A n + (-A n / D n) * D n = 0
    rw [div_mul_cancel₀ _ hd, add_neg_cancel]

theorem stable_limit (L : Finset ι) (m : Finset ι → ℂ) (M : ℕ → Finset ι → ℂ)
    (he : m ∅ ≠ 0) (hc : ∀ S, Tendsto (fun n => M n S) atTop (𝓝 (m S)))
    (hn : ∀ᶠ n in atTop, ∀ z : ι → ℂ, (∀ i ∈ L, 0 < (z i).im) → poly L (M n) z ≠ 0) :
    ∀ z : ι → ℂ, (∀ i ∈ L, 0 < (z i).im) → poly L m z ≠ 0 := by
  intro z hz hzero
  have hp (y : ι → ℂ) : Tendsto (fun n => poly L (M n) y) atTop (𝓝 (poly L m y)) := by
    unfold poly
    exact tendsto_finsetSum _ fun S _ => (hc S).mul tendsto_const_nhds
  -- Move the coordinates to a common point in the upper half-plane one by one.
  have hmove (w : ℂ) (hw : 0 < w.im) (T : Finset ι) (hT : T ⊆ L) :
      poly L m (T.piecewise (fun _ => w) z) = 0 := by
    induction T using Finset.induction_on with
    | empty => simpa using hzero
    | @insert i T _ ih =>
      obtain ⟨hi, hTL⟩ := insert_subset_iff.mp hT
      rw [piecewise_insert]
      refine zero_update_of_limit hp hn ?_ (ih hTL) hi w
      intro j hj
      exact T.piecewise_cases (fun _ => w) z (i := j) (fun u => 0 < u.im) hw (hz j hj)
  -- Approach the origin on the positive imaginary diagonal.
  let f (t : ℝ) := poly L m (L.piecewise (fun _ => (t : ℂ) * Complex.I) z)
  have hf : Continuous f := by
    unfold f poly
    refine continuous_finsetSum _ fun S hS => continuous_const.mul (continuous_finsetProd _ ?_)
    intro i hi
    simp only [piecewise_eq_of_mem _ _ _ (mem_powerset.mp hS hi)]
    fun_prop
  have hlim : Tendsto f (𝓝[>] 0) (𝓝 (f 0)) := hf.continuousWithinAt
  have hf0 : f 0 = 0 := by
    refine tendsto_nhds_unique_of_eventuallyEq hlim tendsto_const_nhds ?_
    filter_upwards [self_mem_nhdsWithin] with t ht
    exact hmove ((t : ℂ) * Complex.I) (by simpa using (show 0 < t from ht)) L (Subset.refl L)
  have hconst : f 0 = m ∅ := by
    unfold f poly
    rw [sum_eq_single_of_mem ∅ (by simp)]
    · simp
    · intro S hS hne
      obtain ⟨i, hi⟩ := ne_empty_iff_nonempty.mp hne
      rw [prod_eq_zero hi, mul_zero]
      simp [mem_powerset.mp hS hi]
  exact he (hconst.symm.trans hf0)

end Spin
