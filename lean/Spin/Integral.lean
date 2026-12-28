-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Spin.Imports
@[expose] public section
noncomputable section
open Filter Topology Finset
namespace Spin

open MeasureTheory

private lemma abs_finset_product {ι : Type} (K : Finset ι) (a : ι → ℝ) :
    |∏ i ∈ K, a i| = ∏ i ∈ K, |a i| := by
  classical
  induction K using Finset.induction_on with
  | empty => simp
  | @insert i K hi ih =>
      simp only [Finset.prod_insert hi, abs_mul, ih]

private lemma one_add_div_power_bound (a B : ℝ) (hB : 0 ≤ B)
    (ha : |a| ≤ B) (n : ℕ) :
    |(1 + a / (n : ℝ)) ^ n| ≤ Real.exp B := by
  by_cases hn : n = 0
  · subst n
    simpa using (Real.exp_le_exp.mpr hB)
  · have hn' : (0 : ℝ) < (n : ℝ) := by
      exact_mod_cast Nat.pos_of_ne_zero hn
    have hbase : |1 + a / (n : ℝ)| ≤ Real.exp (B / (n : ℝ)) := by
      calc
        |1 + a / (n : ℝ)| ≤ |(1 : ℝ)| + |a / (n : ℝ)| := by
          simpa only [Real.norm_eq_abs] using
            (norm_add_le (1 : ℝ) (a / (n : ℝ)))
        _ = 1 + |a| / (n : ℝ) := by
          rw [abs_one, abs_div, abs_of_pos hn']
        _ ≤ 1 + B / (n : ℝ) := by
          exact add_le_add le_rfl (div_le_div_of_nonneg_right ha hn'.le)
        _ ≤ Real.exp (B / (n : ℝ)) := by
          linarith [Real.add_one_le_exp (B / (n : ℝ))]
    calc
      |(1 + a / (n : ℝ)) ^ n| = |1 + a / (n : ℝ)| ^ n :=
        abs_pow _ _
      _ ≤ Real.exp (B / (n : ℝ)) ^ n :=
        pow_le_pow_left₀ (abs_nonneg _) hbase n
      _ = Real.exp B := by
        rw [← Real.exp_natCast_mul]
        congr 1
        field_simp [ne_of_gt hn']

private lemma product_power_bound {ι : Type} (K : Finset ι) (a : ι → ℝ)
    (B : ℝ) (hB : 0 ≤ B) (ha : ∀ i ∈ K, |a i| ≤ B) (n : ℕ) :
    |∏ i ∈ K, (1 + a i / (n : ℝ)) ^ n| ≤ Real.exp B ^ K.card := by
  classical
  revert ha
  induction K using Finset.induction_on with
  | empty =>
      intro ha
      simp
  | @insert i K hi ih =>
      intro ha
      have hsingle :
          |(1 + a i / (n : ℝ)) ^ n| ≤ Real.exp B :=
        one_add_div_power_bound (a i) B hB
          (ha i (Finset.mem_insert_self i K)) n
      have hrest :
          |∏ j ∈ K, (1 + a j / (n : ℝ)) ^ n| ≤ Real.exp B ^ K.card :=
        ih (fun j hj => ha j (Finset.mem_insert_of_mem hj))
      calc
        |∏ j ∈ insert i K, (1 + a j / (n : ℝ)) ^ n| =
            |(1 + a i / (n : ℝ)) ^ n| *
              |∏ j ∈ K, (1 + a j / (n : ℝ)) ^ n| := by
          rw [Finset.prod_insert hi, abs_mul]
        _ ≤ Real.exp B * Real.exp B ^ K.card :=
          mul_le_mul hsingle hrest (abs_nonneg _) (Real.exp_pos B).le
        _ = Real.exp B ^ (insert i K).card := by
          rw [Finset.card_insert_of_notMem hi, pow_succ]
          exact mul_comm _ _

private lemma product_power_tendsto {ι : Type} (K : Finset ι) (a : ι → ℝ) :
    Tendsto (fun n : ℕ => ∏ i ∈ K, (1 + a i / (n : ℝ)) ^ n)
      atTop (𝓝 (Real.exp (∑ i ∈ K, a i))) := by
  classical
  induction K using Finset.induction_on with
  | empty =>
      simp
  | @insert i K hi ih =>
      simpa only [Finset.prod_insert hi, Finset.sum_insert hi, Real.exp_add] using
        (Real.tendsto_one_add_div_pow_exp (a i)).mul ih

theorem exp_product_limit {X ι : Type} [MeasurableSpace X] (μ : Measure X) [IsFiniteMeasure μ]
    (K : Finset ι) (b : ι → X → ℝ) (g : X → ℂ)
    (hb : ∀ i ∈ K, Measurable (b i)) (hg : Measurable g)
    (B C : ℝ) (hB : 0 ≤ B) (_hC : 0 ≤ C)
    (hu : ∀ i ∈ K, ∀ x, |b i x| ≤ B) (hv : ∀ x, ‖g x‖ ≤ C) :
    Tendsto (fun n : ℕ => ∫ x, ((∏ i ∈ K, (1 + b i x / (n : ℝ)) ^ n : ℝ) : ℂ) * g x ∂μ)
      atTop (𝓝 (∫ x, ((Real.exp (∑ i ∈ K, b i x)) : ℂ) * g x ∂μ)) := by
  classical
  have hmeas (n : ℕ) :
      Measurable (fun x : X =>
        ((∏ i ∈ K, (1 + b i x / (n : ℝ)) ^ n : ℝ) : ℂ) * g x) := by
    have hp :
        Measurable (fun x : X => ∏ i ∈ K, (1 + b i x / (n : ℝ)) ^ n) := by
      exact Finset.measurable_prod K fun i hi =>
        (measurable_const.add ((hb i hi).div_const (n : ℝ))).pow_const n
    exact (Complex.continuous_ofReal.measurable.comp hp).mul hg
  have hdom (n : ℕ) (x : X) :
      ‖((∏ i ∈ K, (1 + b i x / (n : ℝ)) ^ n : ℝ) : ℂ) * g x‖ ≤
        Real.exp B ^ K.card * C := by
    have hp := product_power_bound K (fun i => b i x) B hB
      (fun i hi => hu i hi x) n
    calc
      ‖((∏ i ∈ K, (1 + b i x / (n : ℝ)) ^ n : ℝ) : ℂ) * g x‖ =
          |∏ i ∈ K, (1 + b i x / (n : ℝ)) ^ n| * ‖g x‖ := by
        simp only [norm_mul, Complex.norm_real, Real.norm_eq_abs]
      _ ≤ Real.exp B ^ K.card * C :=
        mul_le_mul hp (hv x) (norm_nonneg _)
          (pow_nonneg (Real.exp_pos B).le _)
  have hlim (x : X) :
      Tendsto (fun n : ℕ =>
        ((∏ i ∈ K, (1 + b i x / (n : ℝ)) ^ n : ℝ) : ℂ) * g x)
        atTop (𝓝 (((Real.exp (∑ i ∈ K, b i x)) : ℂ) * g x)) := by
    exact ((Complex.continuous_ofReal.tendsto _).comp
      (product_power_tendsto K (fun i => b i x))).mul tendsto_const_nhds
  exact tendsto_integral_of_dominated_convergence
    (fun _ : X => Real.exp B ^ K.card * C)
    (fun n => (hmeas n).aestronglyMeasurable)
    (integrable_const _)
    (fun n => Filter.Eventually.of_forall (hdom n))
    (Filter.Eventually.of_forall hlim)

end Spin
