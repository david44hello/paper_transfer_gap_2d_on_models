-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Spin.Imports
public import Spin.Free
@[expose] public section
noncomputable section
open Filter Topology Finset
namespace Spin

/-- A box law is filled outside the square before translation. The finite set
`support d a` accounts for the sites of the test, the conditional region and
its neighbors. The barycentre represents all tests simultaneously. -/
structure FreeModel (K A D : Type) [TopologicalSpace K] where
  test : A → C(K, ℝ)
  barycentre : ∀ {ι : Type} (s : Finset ι), s.Nonempty → ∀ x : ι → K,
    ∃ μ : K, ∀ a, test a μ = (∑ i ∈ s, test a (x i)) / (s.card : ℝ)
  shift : Site → A → A
  shift_zero : ∀ a, shift 0 a = a
  shift_add : ∀ p u a, shift p (shift u a) = shift (p + u) a
  translate : Site → K → K
  test_translate : ∀ p a μ, test a (translate p μ) = test (shift p a) μ
  conditional : D → A → A
  dot : ℕ → A
  box : ℕ → K
  support : D → A → Finset Site
  box_spec : ∀ (n : ℕ), 0 < n → ∀ p d a,
    (∀ z ∈ support d a, p + z ∈ square n 0) →
    test (shift p (conditional d a)) (box n) = test (shift p a) (box n)

namespace FreeModel

/-- One layer beyond the largest coordinate displacement, also defined for ∅. -/
def margin (s : Finset Site) : ℕ :=
  s.sup (fun z => max z.1.natAbs z.2.natAbs) + 1

/-- An origin in the interior places the entire translated support in the box. -/
theorem support_inside (s : Finset Site) {n : ℕ} {p : Site}
    (hp : p ∈ square n (margin s)) : ∀ z ∈ s, p + z ∈ square n 0 := by
  intro z hz
  have hb := Finset.le_sup (f := fun z : Site => max z.1.natAbs z.2.natAbs) hz
  obtain ⟨hx, hy⟩ := max_le_iff.mp hb
  simp only [square, mem_product, mem_Ico, Prod.fst_add, Prod.snd_add, margin] at hp ⊢
  omega

private theorem square_size (n : ℕ) : (square n 0).card = n ^ 2 := by
  simp [square, card_product, Int.card_Ico, sq]

variable {K A D : Type} [TopologicalSpace K] (B : FreeModel K A D)

/-- View the law of the square from the site p, including exterior sites. -/
def free (n : ℕ) (p : Site) : K := B.translate p (B.box n)

theorem test_free (a : A) (n : ℕ) (p : Site) :
    B.test a (B.free n p) = B.test (B.shift p a) (B.box n) :=
  B.test_translate p a (B.box n)

theorem test_free_zero (a : A) (n : ℕ) : B.test a (B.free n 0) = B.test a (B.box n) := by
  rw [B.test_free, B.shift_zero]

theorem shift_spec (n : ℕ) (p u : Site) (a : A) :
    B.test (B.shift u a) (B.free n p) = B.test a (B.free n (p + u)) := by
  rw [B.test_free, B.test_free, B.shift_add]

theorem exists_average (n : ℕ) (hn : 0 < n) :
    ∃ μ : K, ∀ a, B.test a μ = squareMean n (fun p => B.test a (B.free n p)) := by
  have hs : (square n 0).Nonempty := by
    rw [← card_pos, square_size]
    exact pow_pos hn _
  obtain ⟨μ, hμ⟩ := B.barycentre (square n 0) hs (B.free n)
  refine ⟨μ, fun a => ?_⟩
  rw [hμ a, square_size, Nat.cast_pow, squareMean]

/-- Uniform choice of the origin. For side zero we just keep the given law. -/
def average (n : ℕ) : K :=
  if hn : 0 < n then (B.exists_average n hn).choose else B.box n

theorem mean_spec (n : ℕ) (hn : 0 < n) (a : A) :
    B.test a (B.average n) = squareMean n (fun p => B.test a (B.free n p)) := by
  rw [average, dite_eq_left hn]
  exact (B.exists_average n hn).choose_spec a

theorem interior (d : D) (a : A) :
    ∃ k, ∀ n p, p ∈ square n k →
      B.test (B.conditional d a) (B.free n p) = B.test a (B.free n p) := by
  refine ⟨margin (B.support d a), ?_⟩
  intro n p hp
  have hn : 0 < n := by
    simp only [square, mem_product, mem_Ico] at hp
    omega
  rw [B.test_free, B.test_free]
  exact B.box_spec n hn p d a (support_inside _ hp)

/-- Supply the uniformly averaged laws and identities used in the free limit. -/
def toFreeBoxes : FreeBoxes K A D where
  test := B.test
  shift := B.shift
  conditional := B.conditional
  dot := B.dot
  free := B.free
  average := B.average
  mean_spec := B.mean_spec
  shift_spec := B.shift_spec
  interior := B.interior

/-- The finite spin estimate can be supplied for pairs in the unshifted box. -/
theorem classicalON_of_pair
    (hpair : ∃ C q : ℝ, 0 < C ∧ 0 < q ∧ q < 1 ∧ ∀ n h : ℕ,
      ∀ p ∈ square n 0, p + ((h : ℤ), 0) ∈ square n 0 →
        B.test (B.shift p (B.dot h)) (B.box n) ≤ C * q ^ h) :
    ClassicalON B.toFreeBoxes := by
  obtain ⟨C, q, hC, hq, hq1, hb⟩ := hpair
  refine ⟨C, q, hC, hq, hq1, ?_⟩
  intro n h p hp
  change B.test (B.dot h) (B.free n p) ≤ C * q ^ h
  rw [B.test_free]
  apply hb n h p <;>
    simp only [square, mem_product, mem_Ico, Prod.fst_add, Prod.snd_add] at hp ⊢ <;> omega

section Probability

open MeasureTheory
open scoped ENNReal

variable {X : Type} [TopologicalSpace X] [CompactSpace X] [MeasurableSpace X] [BorelSpace X]

/-- On laws of configurations, continuous observables give continuous tests. -/
def expectation (f : C(X, ℝ)) : C(ProbabilityMeasure X, ℝ) :=
  ⟨fun μ => ∫ x, f x ∂μ, ProbabilityMeasure.continuous_integral_of_compactSpace f⟩

/-- Pushing the law forward by a configuration shift pulls back the test. -/
theorem expectation_map (f : C(X, ℝ)) (τ : C(X, X)) (μ : ProbabilityMeasure X) :
    expectation f (μ.map τ) = expectation (f.comp τ) μ :=
  integral_map τ.continuous.measurable.aemeasurable f.continuous.aestronglyMeasurable

/-- Uniform mixtures of probability laws realize the required barycentres.
Different sample indices may give the same law. -/
theorem expectation_barycentre (f : A → C(X, ℝ)) {ι : Type} (s : Finset ι)
    (hs : s.Nonempty) (x : ι → ProbabilityMeasure X) :
    ∃ μ : ProbabilityMeasure X, ∀ a, expectation (f a) μ =
      (∑ i ∈ s, expectation (f a) (x i)) / (s.card : ℝ) := by
  let ν : Measure X := (s.card : ℝ≥0∞)⁻¹ • ∑ i ∈ s, (x i : Measure X)
  have hν : IsProbabilityMeasure ν := by
    constructor
    simp only [ν, smul_apply, smul_eq_mul, sum_apply, measure_univ, sum_const,
      nsmul_eq_mul, mul_one]
    exact ENNReal.inv_mul_cancel (by exact_mod_cast hs.card_pos.ne') (by simp)
  refine ⟨⟨ν, hν⟩, fun a => ?_⟩
  have hi : ∀ i ∈ s, Integrable (f a) (x i : Measure X) :=
    fun _ _ => (f a).continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  change (∫ y, f a y ∂ν) = (∑ i ∈ s, ∫ y, f a y ∂(x i : Measure X)) / (s.card : ℝ)
  unfold ν
  rw [integral_smul_measure, integral_finsetSum_measure hi,
    ENNReal.toReal_inv, ENNReal.toReal_natCast, smul_eq_mul, div_eq_mul_inv, mul_comm]

/-- Specialization to probability laws on a compact configuration space.
Here `τ p` translates configurations, and `f` interprets local tests as functions. -/
def ofProbability (f : A → C(X, ℝ)) (τ : Site → C(X, X)) (shift : Site → A → A)
    (shift_zero : ∀ a, shift 0 a = a)
    (shift_add : ∀ p u a, shift p (shift u a) = shift (p + u) a)
    (f_shift : ∀ p a, f (shift p a) = (f a).comp (τ p))
    (conditional : D → A → A) (dot : ℕ → A) (box : ℕ → ProbabilityMeasure X)
    (support : D → A → Finset Site)
    (box_spec : ∀ (n : ℕ), 0 < n → ∀ p d a,
      (∀ z ∈ support d a, p + z ∈ square n 0) →
      (∫ x, f (shift p (conditional d a)) x ∂(box n)) = ∫ x, f (shift p a) x ∂(box n)) :
    FreeModel (ProbabilityMeasure X) A D where
  test a := expectation (f a)
  barycentre := expectation_barycentre f
  shift := shift
  shift_zero := shift_zero
  shift_add := shift_add
  translate p μ := μ.map (τ p)
  test_translate p a μ := by
    rw [f_shift]
    exact expectation_map (f a) (τ p) μ
  conditional := conditional
  dot := dot
  box := box
  support := support
  box_spec := box_spec

end Probability

end FreeModel
end Spin
