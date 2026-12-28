-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Spin.Imports
public import Spin.Exchange
@[expose] public section
noncomputable section
open Filter Topology Finset
namespace Spin

open MeasureTheory

variable {V Y : Type} [DecidableEq V]

private theorem resampling_mix_twice (d : Finset V) (x y z : V → Y) :
    mix d (mix d x y) z = mix d x z := by
  funext i
  by_cases hi : i ∈ d <;> simp [mix, hi]

private theorem resampling_mix_cancel (d : Finset V) (x y : V → Y) :
    mix d (mix d x y) (mix d y x) = x := by
  funext i
  by_cases hi : i ∈ d <;> simp [mix, hi]

private theorem resampling_mix_continuous [TopologicalSpace Y] (d : Finset V) :
    Continuous (fun z : (V → Y) × (V → Y) => mix d z.1 z.2) := by
  apply continuous_pi
  intro i
  by_cases hi : i ∈ d
  · simp only [mix, ite_eq_left hi]
    exact (continuous_apply i).comp continuous_snd
  · simp only [mix, ite_eq_right hi]
    exact (continuous_apply i).comp continuous_fst

variable [Countable V] [TopologicalSpace Y] [CompactSpace Y] [T2Space Y]
    [SecondCountableTopology Y] [MeasurableSpace Y] [BorelSpace Y]

private theorem resampling_average_continuous (d : Finset V)
    (μ : Measure (V → Y)) [IsProbabilityMeasure μ] (u : C(V → Y,ℝ)) :
    Continuous (fun x => ∫ y, u (mix d x y) ∂μ) := by
  simpa only [Measure.restrict_univ] using
    continuous_parametric_integral_of_continuous (μ := μ)
      (f := fun x y => u (mix d x y))
      (u.continuous.comp (resampling_mix_continuous d)) isCompact_univ

omit [T2Space Y] in
private theorem resampling_average_pos (d : Finset V)
    (μ : Measure (V → Y)) [IsProbabilityMeasure μ]
    (w : C(V → Y,ℝ)) (hw : ∀ x, 0 < w x) (x : V → Y) :
    0 < ∫ y, w (mix d x y) ∂μ := by
  have hc : Continuous (fun y => w (mix d x y)) :=
    w.continuous.comp ((resampling_mix_continuous d).comp (continuous_const.prodMk continuous_id))
  have hi : Integrable (fun y => w (mix d x y)) μ :=
    hc.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hs : Function.support (fun y => w (mix d x y)) = Set.univ :=
    Set.eq_univ_of_forall fun y => (hw (mix d x y)).ne'
  rw [integral_pos_iff_support_of_nonneg (fun y => (hw (mix d x y)).le) hi, hs]
  simp

/-- The normalized weighted average of a continuous observable varies continuously
with the original configuration. -/
theorem exists_continuous_resampling (d : Finset V) (ν : Measure Y) [IsProbabilityMeasure ν]
    (w f : C(V → Y,ℝ)) (hw : ∀ x, 0 < w x) :
    ∃ g : C(V → Y,ℝ), ∀ x,
      g x * (∫ y, w (mix d x y) ∂Measure.infinitePi (fun _ : V => ν)) =
        ∫ y, f (mix d x y) * w (mix d x y) ∂Measure.infinitePi (fun _ : V => ν) := by
  let μ := Measure.infinitePi (fun _ : V => ν)
  have hn := resampling_average_continuous d μ (f * w)
  have hz := resampling_average_continuous d μ w
  have hne := fun x => (resampling_average_pos d μ w hw x).ne'
  exact ⟨⟨_, hn.div hz hne⟩, fun x => div_mul_cancel₀ _ (hne x)⟩

omit [T2Space Y] in
private theorem resampling_exchange_integrals (d : Finset V) (ν : Measure Y)
    [IsProbabilityMeasure ν] {F : (V → Y) × (V → Y) → ℝ} (hF : Continuous F) :
    let μ := Measure.infinitePi (fun _ : V => ν)
    (∫ x, ∫ y, F (x, y) ∂μ ∂μ) = ∫ x, ∫ y, F (mix d x y, mix d y x) ∂μ ∂μ := by
  intro μ
  have hp := exchange_preserving d ν
  have hi : Integrable F (μ.prod μ) :=
    hF.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have he := integral_map_of_stronglyMeasurable (μ := μ.prod μ)
    hp.measurable hF.stronglyMeasurable
  rw [hp.map_eq] at he
  exact (integral_prod _ hi).symm.trans
    (he.trans (integral_prod _ (hp.integrable_comp_of_integrable hi)))

/-- When `W / w` is unchanged by resampling on `d`, averaging with the local
weight `w` preserves the integral against the global weight `W`. -/
theorem resampling_integral (d : Finset V) (ν : Measure Y) [IsProbabilityMeasure ν]
    (w W f g : C(V → Y,ℝ)) (hw : ∀ x, 0 < w x)
    (hr : ∀ x y, W x * w (mix d x y) = W (mix d x y) * w x)
    (hg : ∀ x, g x * (∫ y, w (mix d x y) ∂Measure.infinitePi (fun _ : V => ν)) =
      ∫ y, f (mix d x y) * w (mix d x y) ∂Measure.infinitePi (fun _ : V => ν)) :
    let μ := Measure.infinitePi (fun _ : V => ν)
    (∫ x, g x * W x ∂μ) = ∫ x, f x * W x ∂μ := by
  intro μ
  let Z := fun x => ∫ y, w (mix d x y) ∂μ
  have hZ : Continuous Z := resampling_average_continuous d μ w
  have hne (x) : Z x ≠ 0 := (resampling_average_pos d μ w hw x).ne'
  have hZm (x y) : Z (mix d x y) = Z x := by
    simp only [Z, resampling_mix_twice]
  let F := fun z : (V → Y) × (V → Y) =>
    f (mix d z.1 z.2) * w (mix d z.1 z.2) * (W z.1 / Z z.1)
  have hF : Continuous F :=
    ((f.continuous.mul w.continuous).comp (resampling_mix_continuous d)).mul
      ((W.continuous.div hZ hne).comp continuous_fst)
  -- Exchanging moves the observable back to x and leaves the normalizer unchanged.
  have hex (x y) : F (mix d x y, mix d y x) = w (mix d x y) * (f x * W x / Z x) := by
    dsimp only [F]
    rw [resampling_mix_cancel, hZm, ← mul_div_assoc, ← mul_div_assoc,
      mul_assoc (f x) (w x), mul_comm (w x), ← hr x y]
    ring
  calc
    (∫ x, g x * W x ∂μ) = ∫ x, ∫ y, F (x, y) ∂μ ∂μ := by
      refine integral_congr_ae (Eventually.of_forall fun x => ?_)
      dsimp only [F]
      rw [integral_mul_const, ← hg x]
      change g x * W x = g x * Z x * (W x / Z x)
      rw [mul_assoc, mul_div_cancel₀ _ (hne x)]
    _ = ∫ x, ∫ y, F (mix d x y, mix d y x) ∂μ ∂μ :=
      resampling_exchange_integrals d ν hF
    _ = ∫ x, f x * W x ∂μ := by
      refine integral_congr_ae (Eventually.of_forall fun x => ?_)
      simp_rw [hex]
      rw [integral_mul_const]
      exact mul_div_cancel₀ _ (hne x)

end Spin
