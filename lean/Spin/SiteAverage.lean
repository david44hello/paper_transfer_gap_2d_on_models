-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Spin.Exchange
@[expose] public section
noncomputable section
open Filter Topology Finset
namespace Spin

open MeasureTheory
open scoped ComplexConjugate

private theorem site_mix_continuous {V Y : Type} [DecidableEq V] [TopologicalSpace Y]
    (d : Finset V) (x : V → Y) : Continuous (mix d x) := by
  apply continuous_pi
  intro i
  by_cases hi : i ∈ d
  · simp only [mix, ite_eq_left hi]
    exact continuous_apply i
  · simp only [mix, ite_eq_right hi]
    exact continuous_const

-- Project the exchange of two configurations onto its first coordinate.
private theorem site_resample {V Y : Type} [Fintype V] [DecidableEq V] [TopologicalSpace Y]
    [CompactSpace Y] [T2Space Y] [SecondCountableTopology Y] [MeasurableSpace Y] [BorelSpace Y]
    (d : Finset V) (ν : Measure Y) [IsProbabilityMeasure ν]
    {H : (V → Y) → ℂ} (hH : Continuous H) :
    let μ := Measure.infinitePi (fun _ : V => ν)
    (∫ x, H x ∂μ) = ∫ x, ∫ y, H (mix d x y) ∂μ ∂μ := by
  intro μ
  have hp : MeasurePreserving (fun p : (V → Y) × (V → Y) => mix d p.1 p.2)
      (μ.prod μ) μ := measurePreserving_fst.comp (exchange_preserving d ν)
  have hi : Integrable H μ :=
    hH.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have he := integral_map_of_stronglyMeasurable (μ := μ.prod μ)
    hp.measurable hH.stronglyMeasurable
  rw [hp.map_eq] at he
  exact he.trans (integral_prod _ (hp.integrable_comp_of_integrable hi))

/-- With the fixed sites held constant, the two reflected observables average
to a complex number and its conjugate. -/
theorem site_average {V Y : Type} [Fintype V] [DecidableEq V] [TopologicalSpace Y]
    [CompactSpace Y] [T2Space Y] [SecondCountableTopology Y] [MeasurableSpace Y] [BorelSpace Y]
    (ν : Measure Y) [IsProbabilityMeasure ν] (A B : Finset V) (hd : Disjoint A B)
    (σ : Equiv.Perm V) (hi : ∀ i, σ (σ i) = i)
    (hs : ∀ i, σ i ∈ A ↔ i ∈ B) (hf : ∀ i, i ∉ A → i ∉ B → σ i = i)
    (F : C(V → Y,ℂ)) (hF : ∀ x y, (∀ i, i ∉ B → x i = y i) → F x = F y) :
    let μ := Measure.pi (fun _ : V => ν)
    let z := ∫ x, conj (F x) * F (x ∘ σ) ∂μ
    0 ≤ z.re ∧ z.im = 0 := by
  rw [← Measure.infinitePi_eq_pi]
  intro μ z
  let H (x : V → Y) := conj (F x) * F (x ∘ σ)
  have hH : Continuous H :=
    (Complex.continuous_conj.comp F.continuous).mul
      (F.continuous.comp (continuous_pi fun i => continuous_apply (σ i)))
  -- Keep x on the fixed sites, take y on B and w on A.
  let R (x y w : V → Y) := mix (A ∪ B) x (mix A y w)
  have hsplit (x y w : V → Y) :
      H (R x y w) = conj (F (mix A x w)) * F (mix A x (y ∘ σ)) := by
    have hl : F (R x y w) = F (mix A x w) := by
      apply hF
      intro i hib
      by_cases hia : i ∈ A <;> simp [R, mix, hia, hib]
    have hr : F (R x y w ∘ σ) = F (mix A x (y ∘ σ)) := by
      apply hF
      intro i hib
      by_cases hia : i ∈ A
      · have hσb : σ i ∈ B := (hs (σ i)).mp (by rwa [hi])
        have hσa := disjoint_left.mp hd.symm hσb
        simp [R, mix, hia, hσb, hσa]
      · simp [R, mix, hf i hia hib, hia, hib]
    simp only [H, hl, hr]
  let g (x : V → Y) := ∫ y, F (mix A x y) ∂μ
  have havg (x : V → Y) :
      (∫ y, H (mix (A ∪ B) x y) ∂μ) = (Complex.normSq (g x) : ℂ) := by
    have hc : Continuous (fun y => H (mix (A ∪ B) x y)) :=
      hH.comp (site_mix_continuous _ _)
    rw [site_resample A ν hc]
    change (∫ y, ∫ w, H (R x y w) ∂μ ∂μ) = _
    simp_rw [hsplit, integral_mul_const, integral_conj]
    rw [integral_const_mul, Complex.normSq_eq_conj_mul_self]
    have hp := reindex_preserving σ ν
    have he := integral_map_of_stronglyMeasurable (μ := μ) hp.measurable
      (F.continuous.comp (site_mix_continuous A x)).stronglyMeasurable
    rw [hp.map_eq] at he
    exact congrArg (fun v => conj (g x) * v) he.symm
  have hz : z = ((∫ x, Complex.normSq (g x) ∂μ : ℝ) : ℂ) := by
    change (∫ x, H x ∂μ) = _
    rw [site_resample (A ∪ B) ν hH, ← integral_complex_ofReal]
    exact integral_congr_ae (Eventually.of_forall havg)
  rw [hz, Complex.ofReal_re, Complex.ofReal_im]
  exact ⟨integral_nonneg fun x => Complex.normSq_nonneg _, rfl⟩

end Spin
