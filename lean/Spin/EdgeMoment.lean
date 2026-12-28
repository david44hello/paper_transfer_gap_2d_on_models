-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Spin.Imports
public import Spin.Plane
public import Spin.SignLift
public import Spin.Lists
@[expose] public section
noncomputable section
open Filter Topology Finset
namespace Spin

open MeasureTheory
variable {N : ℕ} {V E X : Type} [Fintype E] [TopologicalSpace X]

/-- The real part of a real-valued observable uses the same normalization as
the real integrals in the sign comparison. -/
private theorem expect_re_of_real [CompactSpace X] [MeasurableSpace X] [BorelSpace X]
    (μ : Measure X) [IsFiniteMeasure μ] (w : C(X,ℝ)) (g : C(X,ℂ)) (f : X → ℝ)
    (hg : ∀ x, g x = (f x : ℂ)) :
    (expect μ w g).re = (∫ x, f x * w x ∂μ) / (∫ x, w x ∂μ) := by
  have hmul (x : X) : (w x : ℂ) * g x = ((f x * w x : ℝ) : ℂ) := by
    rw [hg, Complex.ofReal_mul, mul_comm]
  change ((∫ x, (w x : ℂ) * 1 ∂μ)⁻¹ * (∫ x, (w x : ℂ) * g x ∂μ)).re = _
  simp only [mul_one, hmul, integral_complex_ofReal, ← Complex.ofReal_inv,
    ← Complex.ofReal_mul, Complex.ofReal_re]
  rw [div_eq_mul_inv, mul_comm]

/-- On the unit interval the single-edge Ising estimate controls a square. -/
private theorem edge_square_le {β u : ℝ} (hβ : 0 < β) (hu : 0 ≤ u) (hu1 : u ≤ 1) :
    β / Real.exp β * u ^ 2 ≤ u * Real.tanh (β * u) := by
  have hz := mul_nonneg hβ.le hu
  have hs := Real.self_le_sinh_iff.mpr hz
  have hc : Real.cosh (β * u) ≤ Real.exp β := calc
    _ ≤ Real.cosh (β * u) + Real.sinh (β * u) := le_add_of_nonneg_right (hz.trans hs)
    _ = Real.exp (β * u) := Real.cosh_add_sinh _
    _ ≤ Real.exp β := Real.exp_le_exp.mpr (mul_le_of_le_one_right hβ.le hu1)
  rw [Real.tanh_eq_sinh_div_cosh]
  calc
    _ = u * (β * u / Real.exp β) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (div_le_div₀ (hz.trans hs) hs (Real.cosh_pos _) hc) hu

variable [CompactSpace X] [MeasurableSpace X] [BorelSpace X]

private theorem edge_square_integral (μ : Measure X) [IsFiniteMeasure μ]
    (w : C(X,ℝ)) (hw : ∀ x, 0 < w x) (f : X → ℝ) (hc : Continuous f)
    (hf : ∀ x, |f x| ≤ 1) {β : ℝ} (hβ : 0 < β) :
    β / Real.exp β * (∫ x, f x ^ 2 * w x ∂μ) ≤
      ∫ x, |f x| * Real.tanh (β * |f x|) * w x ∂μ := by
  have ht : Continuous (fun x => Real.tanh (β * |f x|)) := by
    simp_rw [Real.tanh_eq_sinh_div_cosh]
    have hz : Continuous (fun x => β * |f x|) := continuous_const.mul hc.abs
    exact (Real.continuous_sinh.comp hz).div (Real.continuous_cosh.comp hz)
      (fun x => (Real.cosh_pos _).ne')
  rw [← integral_const_mul]
  refine integral_mono ?_ ?_ (fun x => ?_)
  · exact (continuous_const.mul ((hc.pow 2).mul w.continuous)).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  · exact ((hc.abs.mul ht).mul w.continuous).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  · have hx := edge_square_le hβ (abs_nonneg (f x)) (hf x)
    rw [sq_abs] at hx
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right hx (hw x).le

/-- The time-edge two-point function bounds a positive multiple of its
four-letter moment, including when a spin coordinate vanishes. -/
theorem edge_four [Fintype V] [DecidableEq V] [DecidableEq E] (G : Graph V E)
    (s : Spins N V X) (μ : Measure X) [IsProbabilityMeasure μ]
    (π : Site → V) (o : Fin N) (h : LocalSigns s μ o) (a : E) (β : ℝ) (hβ : 0 < β)
    (he : G.src a = π (0,0)) (hf : G.dst a = π (1,0)) (hb : G.coupling a = β) :
    let M := finiteMom G s μ π
    let p : Slot N := ((0,0),o)
    let q : Slot N := ((1,0),o)
    0 ≤ (M [p,p,q,q]).re ∧ (β / Real.exp β) * (M [p,p,q,q]).re ≤ (M [p,q]).re := by
  intro M p q
  let f (x : X) := s.coord (G.src a) o x * s.coord (G.dst a) o x
  have hfour : (M [p,p,q,q]).re =
      (∫ x, f x ^ 2 * G.weight s x ∂μ) / (∫ x, G.weight s x ∂μ) := by
    apply expect_re_of_real
    intro x
    simp [p, q, f, he, hf]
    ring
  have htwo : (M [p,q]).re =
      (∫ x, f x * G.weight s x ∂μ) / (∫ x, G.weight s x ∂μ) := by
    apply expect_re_of_real
    intro x
    simp [p, q, f, he, hf]
  rw [hfour, htwo]
  have hZ := (G.weight_integral_pos s μ).le
  constructor
  · exact div_nonneg (integral_nonneg fun x => mul_nonneg (sq_nonneg _) (G.pos s x).le) hZ
  rw [← mul_div_assoc]
  apply div_le_div_of_nonneg_right _ hZ
  have hcoord (v : V) (x : X) : |s.coord v o x| ≤ 1 := by
    rw [← sq_le_one_iff_abs_le_one]
    exact (single_le_sum (f := fun i => s.coord v i x ^ 2)
      (fun i _ => sq_nonneg _) (mem_univ o)).trans_eq (s.unit v x)
  have hbound (x : X) : |f x| ≤ 1 := by
    simp only [f, abs_mul]
    exact (mul_le_of_le_one_left (abs_nonneg _) (hcoord (G.src a) x)).trans (hcoord (G.dst a) x)
  have hc : Continuous f := (s.coord _ o).continuous.mul (s.coord _ o).continuous
  have hsign := signLift_integral G s μ o h a
  simp_rw [hb, mul_assoc β, ← abs_mul] at hsign
  exact (edge_square_integral μ (G.weight s) (G.pos s) f hc hbound hβ).trans hsign

end Spin
