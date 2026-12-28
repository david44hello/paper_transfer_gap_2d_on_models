-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Spin.Imports
public import Spin.Model
public import Spin.Ising
@[expose] public section
noncomputable section
open Filter Topology Finset
namespace Spin

open MeasureTheory

variable {N : ℕ} {V E X : Type} [TopologicalSpace X]

/-- Independent sign changes of coordinate `o` preserve the reference integrals. -/
def LocalSigns [MeasurableSpace X] (s : Spins N V X) (μ : Measure X) (o : Fin N) : Prop :=
  ∀ f : V → Bool, ∃ F : X → X,
    (∀ v x, s.coord v o (F x) = isingSign (f v) * s.coord v o x) ∧
    (∀ v i, i ≠ o → ∀ x, s.coord v i (F x) = s.coord v i x) ∧
    ∀ g : C(X,ℝ), (∫ x, g (F x) ∂μ) = ∫ x, g x ∂μ

/-- At a fixed configuration, reindex all flips by the desired final signs.
At zero either sign represents the coordinate, so use the identity there. -/
private theorem signPermutation (u : V → ℝ) :
    ∃ σ : Equiv.Perm (V → Bool), ∀ (f : V → Bool) (v : V),
      isingSign (σ f v) * u v = |u v| * isingSign (f v) := by
  let flip (f : V → Bool) (v : V) := if 0 ≤ u v then f v else !(f v)
  have hinv : Function.Involutive flip := by
    intro f
    funext v
    by_cases h : 0 ≤ u v <;> simp [flip, h]
  refine ⟨⟨flip, flip, hinv, hinv⟩, fun f v => ?_⟩
  change isingSign (flip f v) * u v = _
  by_cases h : 0 ≤ u v
  · simp only [flip, ite_eq_left h, abs_of_nonneg h, mul_comm]
  · simp only [flip, ite_eq_right h, abs_of_neg (lt_of_not_ge h)]
    cases f v <;> simp [isingSign]

private theorem abs_isingSign (b : Bool) : |isingSign b| = 1 := by
  cases b <;> simp [isingSign]

section
variable [Fintype E]

/-- The exponent contributed by the coordinates other than `o`. -/
private def transverse (G : Graph V E) (s : Spins N V X) (o : Fin N) (x : X) : ℝ :=
  ∑ e, G.coupling e * ∑ i ∈ univ.erase o, s.coord (G.src e) i x * s.coord (G.dst e) i x

/-- When the other coordinates stay fixed, the weight factors into a common
transverse factor and the weight of the sign configuration. -/
private theorem weight_split (G : Graph V E) (s : Spins N V X) (o : Fin N) (x y : X)
    (b : V → ℝ) (f : V → Bool)
    (ho : ∀ v, s.coord v o y = b v * isingSign (f v))
    (ht : ∀ v i, i ≠ o → s.coord v i y = s.coord v i x) :
    G.weight s y = Real.exp (transverse G s o x) *
      Real.exp (∑ e, G.coupling e * b (G.src e) * b (G.dst e) *
        isingSign (f (G.src e)) * isingSign (f (G.dst e))) := by
  change Real.exp (∑ e, G.bond s e y) = _
  unfold transverse
  rw [← Real.exp_add, ← sum_add_distrib]
  congr 1
  refine sum_congr rfl fun e _ => ?_
  simp only [Graph.bond, Spins.dot, smul_apply, smul_eq_mul, sum_apply, mul_apply]
  rw [← add_sum_erase univ (fun i => s.coord (G.src e) i y * s.coord (G.dst e) i y)
    (mem_univ o)]
  have heq : (∑ i ∈ univ.erase o, s.coord (G.src e) i y * s.coord (G.dst e) i y) =
      ∑ i ∈ univ.erase o, s.coord (G.src e) i x * s.coord (G.dst e) i x := by
    refine sum_congr rfl fun i hi => ?_
    rw [ht _ i (mem_erase.mp hi).1, ht _ i (mem_erase.mp hi).1]
  rw [heq, ho, ho]
  ring

private def lowerTerm (G : Graph V E) (s : Spins N V X) (o : Fin N) (a : E) (x : X) : ℝ :=
  |s.coord (G.src a) o x| * |s.coord (G.dst a) o x| *
    Real.tanh (G.coupling a * |s.coord (G.src a) o x| * |s.coord (G.dst a) o x|) *
    G.weight s x

private def pairTerm (G : Graph V E) (s : Spins N V X) (o : Fin N) (a : E) (x : X) : ℝ :=
  s.coord (G.src a) o x * s.coord (G.dst a) o x * G.weight s x

/-- Compare the sums at one point before taking any integrals. The sign
permutation may depend on this point and need not be chosen measurably. -/
private theorem edge_sum_le [Fintype V] [DecidableEq V] [DecidableEq E]
    (G : Graph V E) (s : Spins N V X) (o : Fin N) (a : E)
    (F : (V → Bool) → X → X)
    (ho : ∀ f v x, s.coord v o (F f x) = isingSign (f v) * s.coord v o x)
    (ht : ∀ f v i, i ≠ o → ∀ x, s.coord v i (F f x) = s.coord v i x) (x : X) :
    (∑ f, lowerTerm G s o a (F f x)) ≤ ∑ f, pairTerm G s o a (F f x) := by
  let b (v : V) := |s.coord v o x|
  have hb (v : V) : 0 ≤ b v := abs_nonneg _
  obtain ⟨σ, hσ⟩ := signPermutation (fun v => s.coord v o x)
  have hs (f : V → Bool) (v : V) :
      s.coord v o (F (σ f) x) = b v * isingSign (f v) :=
    (ho (σ f) v x).trans (hσ f v)
  have ha (f : V → Bool) (v : V) : |s.coord v o (F (σ f) x)| = b v := by
    rw [hs, abs_mul, abs_isingSign, mul_one, abs_of_nonneg (hb v)]
  let J (e : E) := G.coupling e * b (G.src e) * b (G.dst e)
  have hJ (e : E) : 0 ≤ J e :=
    mul_nonneg (mul_nonneg (G.ferro e) (hb _)) (hb _)
  let R := Real.exp (transverse G s o x)
  let W (f : V → Bool) :=
    Real.exp (∑ e, J e * isingSign (f (G.src e)) * isingSign (f (G.dst e)))
  have hw (f : V → Bool) : G.weight s (F (σ f) x) = R * W f :=
    weight_split G s o x _ b f (hs f) (fun v i hi => ht (σ f) v i hi x)
  have hk : 0 ≤ b (G.src a) * b (G.dst a) * R :=
    mul_nonneg (mul_nonneg (hb _) (hb _)) (Real.exp_pos _).le
  have h := mul_le_mul_of_nonneg_left (ising_edge_correlation G.src G.dst J hJ a) hk
  rw [mul_sum, mul_sum] at h
  rw [← Equiv.sum_comp σ (fun f => lowerTerm G s o a (F f x)),
      ← Equiv.sum_comp σ (fun f => pairTerm G s o a (F f x))]
  refine le_trans (le_of_eq ?_) (h.trans_eq ?_)
  · refine sum_congr rfl fun f _ => ?_
    unfold lowerTerm
    rw [ha, ha, hw]
    unfold W J
    ring
  · refine sum_congr rfl fun f _ => ?_
    unfold pairTerm
    rw [hs, hs, hw]
    unfold W
    ring

/-- A sign change need not be continuous on `X`. Continuity of all its
transformed spin coordinates suffices for both of the required integrands. -/
private theorem terms_continuous (G : Graph V E) (s : Spins N V X) (o : Fin N) (a : E)
    (T : X → X) (hc : ∀ v i, Continuous (fun x => s.coord v i (T x))) :
    Continuous (fun x => lowerTerm G s o a (T x)) ∧
    Continuous (fun x => pairTerm G s o a (T x)) := by
  have hw : Continuous (fun x => G.weight s (T x)) := by
    change Continuous (fun x => Real.exp (∑ e, G.bond s e (T x)))
    apply Continuous.rexp
    apply continuous_finsetSum _ (fun e _ => ?_)
    simp only [Graph.bond, Spins.dot, smul_apply, smul_eq_mul, sum_apply, mul_apply]
    apply continuous_const.mul
    exact continuous_finsetSum _ (fun i _ => (hc _ i).mul (hc _ i))
  have htan : Continuous Real.tanh := by
    rw [show Real.tanh = (fun z => Real.sinh z / Real.cosh z) from
      funext Real.tanh_eq_sinh_div_cosh]
    exact Real.continuous_sinh.div Real.continuous_cosh (fun z => (Real.cosh_pos z).ne')
  have hu := hc (G.src a) o
  have hv := hc (G.dst a) o
  have hJ : Continuous (fun x => G.coupling a * |s.coord (G.src a) o (T x)| *
      |s.coord (G.dst a) o (T x)|) := (continuous_const.mul hu.abs).mul hv.abs
  exact ⟨((hu.abs.mul hv.abs).mul (htan.comp hJ)).mul hw, (hu.mul hv).mul hw⟩

end

variable [CompactSpace X] [MeasurableSpace X] [BorelSpace X]

/-- Strict positivity of the finite-volume normalization. -/
theorem Graph.weight_integral_pos [Fintype E] (G : Graph V E) (s : Spins N V X)
    (μ : Measure X) [IsProbabilityMeasure μ] :
    0 < ∫ x, G.weight s x ∂μ := by
  exact integral_exp_pos (f := fun x => ∑ e, G.bond s e x)
    ((G.weight s).continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))

/-- Integrate the finite sums and cancel their common number of terms. -/
private theorem integral_le_of_sum_le {ι : Type} [Fintype ι] [Nonempty ι]
    (μ : Measure X) [IsFiniteMeasure μ] (F : ι → X → X)
    (hF : ∀ i, ∀ g : C(X,ℝ), (∫ x, g (F i x) ∂μ) = ∫ x, g x ∂μ)
    (p q : X → ℝ) (hc : Continuous p ∧ Continuous q)
    (hcF : ∀ i, Continuous (fun x => p (F i x)) ∧ Continuous (fun x => q (F i x)))
    (h : ∀ x, (∑ i, p (F i x)) ≤ ∑ i, q (F i x)) :
    (∫ x, p x ∂μ) ≤ ∫ x, q x ∂μ := by
  let P (i : ι) (x : X) := p (F i x)
  let Q (i : ι) (x : X) := q (F i x)
  have hp (i : ι) (_ : i ∈ univ) : Integrable (P i) μ :=
    (hcF i).1.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hq (i : ι) (_ : i ∈ univ) : Integrable (Q i) μ :=
    (hcF i).2.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hip (i : ι) : (∫ x, P i x ∂μ) = ∫ x, p x ∂μ := hF i ⟨p, hc.1⟩
  have hiq (i : ι) : (∫ x, Q i x ∂μ) = ∫ x, q x ∂μ := hF i ⟨q, hc.2⟩
  have hsum := integral_mono (integrable_finsetSum univ hp) (integrable_finsetSum univ hq) h
  rw [integral_finsetSum univ hp, integral_finsetSum univ hq] at hsum
  simp only [hip, hiq, sum_const, card_univ, nsmul_eq_mul] at hsum
  exact le_of_mul_le_mul_left hsum (by positivity)

variable [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]

/-- Unnormalized finite-volume edge comparison by averaging the local flips. -/
theorem signLift_integral (G : Graph V E) (s : Spins N V X)
    (μ : Measure X) [IsProbabilityMeasure μ] (o : Fin N) (h : LocalSigns s μ o) (a : E) :
    (∫ x, |s.coord (G.src a) o x| * |s.coord (G.dst a) o x| *
      Real.tanh (G.coupling a * |s.coord (G.src a) o x| * |s.coord (G.dst a) o x|) *
      G.weight s x ∂μ) ≤
    ∫ x, s.coord (G.src a) o x * s.coord (G.dst a) o x * G.weight s x ∂μ := by
  choose F ho ht hF using h
  refine integral_le_of_sum_le μ F hF (lowerTerm G s o a) (pairTerm G s o a)
    (terms_continuous G s o a id (fun v i => (s.coord v i).continuous)) ?_
    (edge_sum_le G s o a F ho ht)
  intro f
  apply terms_continuous
  intro v i
  by_cases hi : i = o
  · subst i
    simp_rw [ho]
    exact continuous_const.mul (s.coord v o).continuous
  · simp_rw [ht f v i hi]
    exact (s.coord v i).continuous

/-- The finite-volume two-point function dominates the Gibbs average of the
edge magnitude product times the single-edge Ising correlation. -/
theorem signLift_expect (G : Graph V E) (s : Spins N V X)
    (μ : Measure X) [IsProbabilityMeasure μ] (o : Fin N) (h : LocalSigns s μ o) (a : E) :
    (∫ x, |s.coord (G.src a) o x| * |s.coord (G.dst a) o x| *
      Real.tanh (G.coupling a * |s.coord (G.src a) o x| * |s.coord (G.dst a) o x|) *
      G.weight s x ∂μ) / (∫ x, G.weight s x ∂μ) ≤
    (∫ x, s.coord (G.src a) o x * s.coord (G.dst a) o x * G.weight s x ∂μ) /
      (∫ x, G.weight s x ∂μ) := by
  exact div_le_div_of_nonneg_right (signLift_integral G s μ o h a)
    (G.weight_integral_pos s μ).le

end Spin
