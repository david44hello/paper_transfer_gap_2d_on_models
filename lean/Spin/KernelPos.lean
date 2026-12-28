-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Spin.Imports
public import Spin.Integral
@[expose] public section
noncomputable section
open Filter Topology Finset
namespace Spin

open MeasureTheory
open scoped ComplexConjugate

section

variable {X : Type} [TopologicalSpace X]

private def kernelPair (f : C(X,ℂ)) : C(X × X,ℂ) :=
  ⟨fun z => conj (f z.1) * f z.2, by fun_prop⟩

variable [MeasurableSpace X]

private def PositiveKernel (μ : Measure X) (k : X × X → ℝ) : Prop :=
  Continuous k ∧ ∀ f : C(X,ℂ), 0 ≤ (∫ z, (k z : ℂ) * kernelPair f z ∂μ.prod μ).re

variable {μ : Measure X} [IsProbabilityMeasure μ]

private lemma kernel_one_pos (μ : Measure X) [IsProbabilityMeasure μ] :
    PositiveKernel μ (fun _ => 1) := by
  refine ⟨continuous_const, fun f => ?_⟩
  simp only [Complex.ofReal_one, one_mul]
  change 0 ≤ (∫ z : X × X, conj (f z.1) * f z.2 ∂μ.prod μ).re
  rw [integral_prod_mul (fun x => conj (f x)) (fun y => f y), integral_conj,
    ← Complex.normSq_eq_conj_mul_self, Complex.ofReal_re]
  exact Complex.normSq_nonneg _

variable [CompactSpace X] [SecondCountableTopology X] [BorelSpace X]

-- The extra term is the same quadratic form tested against b * f.
private lemma kernel_factor_pos {k : X × X → ℝ} (hk : PositiveKernel μ k)
    (b : C(X,ℝ)) (β : ℝ) (hb : 0 ≤ β) (n : ℕ) :
    PositiveKernel μ (fun z => (1 + β * b z.1 * b z.2 / (n : ℝ)) * k z) := by
  have hc := hk.1
  refine ⟨by fun_prop, fun f => ?_⟩
  let g : C(X,ℂ) := ⟨fun x => (b x : ℂ) * f x, by fun_prop⟩
  have hint (u : C(X,ℂ)) :
      Integrable (fun z => (k z : ℂ) * kernelPair u z) (μ.prod μ) :=
    ((Complex.continuous_ofReal.comp hc).mul (kernelPair u).continuous).integrable_of_hasCompactSupport
      (.of_compactSpace _)
  have hsplit :
      (fun z : X × X => (((1 + β * b z.1 * b z.2 / (n : ℝ)) * k z : ℝ) : ℂ) *
        kernelPair f z) =
      (fun z => (k z : ℂ) * kernelPair f z +
        ((β / (n : ℝ) : ℝ) : ℂ) * ((k z : ℂ) * kernelPair g z)) := by
    funext z
    simp only [kernelPair, g, ContinuousMap.coe_mk, map_mul, Complex.conj_ofReal,
      Complex.ofReal_mul, Complex.ofReal_add, Complex.ofReal_div, Complex.ofReal_one]
    ring
  rw [hsplit, integral_add (hint f) ((hint g).const_mul _), integral_const_mul,
    Complex.add_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
  exact add_nonneg (hk.2 f) (mul_nonneg (div_nonneg hb (Nat.cast_nonneg n)) (hk.2 g))

-- Keep the denominator fixed while inserting each copy of a factor.
private lemma kernel_power_pos {k : X × X → ℝ} (hk : PositiveKernel μ k)
    (b : C(X,ℝ)) (β : ℝ) (hb : 0 ≤ β) (n m : ℕ) :
    PositiveKernel μ (fun z => (1 + β * b z.1 * b z.2 / (n : ℝ)) ^ m * k z) := by
  induction m with
  | zero => simpa only [pow_zero, one_mul] using hk
  | succ m ih =>
    simpa only [pow_succ', mul_assoc] using kernel_factor_pos ih b β hb n

private lemma kernel_product_pos {I : Type} (μ : Measure X) [IsProbabilityMeasure μ]
    (b : I → C(X,ℝ)) (β : ℝ) (hb : 0 ≤ β) (n : ℕ) (s : Finset I) :
    PositiveKernel μ (fun z => ∏ i ∈ s, (1 + β * b i z.1 * b i z.2 / (n : ℝ)) ^ n) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa only [prod_empty] using kernel_one_pos μ
  | @insert i s hi ih =>
    simpa only [prod_insert hi] using kernel_power_pos ih (b i) β hb n n

end

/-- Positivity of the exponential crossing kernel for bond reflection. -/
theorem exp_kernel_pos {X I : Type} [TopologicalSpace X] [CompactSpace X] [SecondCountableTopology X]
    [MeasurableSpace X] [BorelSpace X] [Fintype I]
    (μ : Measure X) [IsProbabilityMeasure μ] (b : I → C(X,ℝ)) (β : ℝ) (hb : 0 ≤ β)
    (f : C(X,ℂ)) :
    0 ≤ (∫ z : X × X, conj (f z.1) * f z.2 *
      (Real.exp (∑ i, β * b i z.1 * b i z.2) : ℂ) ∂μ.prod μ).re := by
  let a (i : I) : C(X × X,ℝ) := ⟨fun z => β * b i z.1 * b i z.2, by fun_prop⟩
  have hbound (i : I) (hi : i ∈ univ) (z : X × X) :
      |a i z| ≤ ∑ j, ‖a j‖ := by
    rw [← Real.norm_eq_abs]
    exact ((a i).norm_coe_le_norm z).trans
      (single_le_sum (f := fun j => ‖a j‖) (fun _ _ => norm_nonneg _) hi)
  have hlim := exp_product_limit (μ.prod μ) univ (fun i => a i) (kernelPair f)
    (fun i _ => (a i).continuous.measurable) (kernelPair f).continuous.measurable
    (∑ i, ‖a i‖) ‖kernelPair f‖ (sum_nonneg fun _ _ => norm_nonneg _) (norm_nonneg _)
    hbound (kernelPair f).norm_coe_le_norm
  have hswap (z : X × X) :
      conj (f z.1) * f z.2 * (Real.exp (∑ i, β * b i z.1 * b i z.2) : ℂ) =
        (Real.exp (∑ i, a i z) : ℂ) * kernelPair f z := mul_comm _ _
  simp_rw [hswap]
  exact ge_of_tendsto' ((Complex.continuous_re.tendsto _).comp hlim)
    fun n => (kernel_product_pos μ b β hb n univ).2 f

end Spin
