-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Spin.Imports
public import Spin.Model
public import Spin.Linear
public import Spin.Pair
@[expose] public section
noncomputable section
open Filter Topology Finset
namespace Spin

open MeasureTheory
open scoped ComplexConjugate

variable {N : ℕ} {V E X ι : Type} [Fintype E] [TopologicalSpace X] [CompactSpace X]
  [MeasurableSpace X] [BorelSpace X]

section
variable (G : Graph V E) (s : Spins N V X) (μ : Measure X) [IsProbabilityMeasure μ]

-- Apply invariance to the continuous weighted observable before composing with F.
private theorem weighted_change (h : SignedSymmetry s μ) (σ : Equiv.Perm (Fin N))
    (ε : Fin N → ℝ) (he : ∀ i, ε i ^ 2 = 1) :
    ∃ F : X → X, (∀ u i y, s.coord u i (F y) = ε i * s.coord u (σ i) y) ∧
      ∀ f : C(X,ℂ), raw μ (G.weight s) f = ∫ y, (G.weight s y : ℂ) * f (F y) ∂μ := by
  obtain ⟨F, hF, hinv⟩ := h σ ε he
  refine ⟨F, hF, fun f => ?_⟩
  have hw := hinv ⟨fun y => (G.weight s y : ℂ) * f y, by fun_prop⟩
  change (∫ y, (G.weight s (F y) : ℂ) * f (F y) ∂μ) = raw μ (G.weight s) f at hw
  simpa only [weight_transform G s σ ε he F hF] using hw.symm

private theorem expect_change (h : SignedSymmetry s μ) (σ : Equiv.Perm (Fin N))
    (ε : Fin N → ℝ) (he : ∀ i, ε i ^ 2 = 1) (f g : C(X,ℂ))
    (hfg : ∀ F : X → X, (∀ u i y, s.coord u i (F y) = ε i * s.coord u (σ i) y) →
      ∀ y, f (F y) = g y) :
    expect μ (G.weight s) f = expect μ (G.weight s) g := by
  obtain ⟨F, hF, hraw⟩ := weighted_change G s μ h σ ε he
  simp only [expect, LinearMap.smul_apply, hraw f, hfg F hF]
  rfl

private def reflectSign (o i : Fin N) : ℝ := if i = o then -1 else 1

private theorem reflectSign_sq (o i : Fin N) : reflectSign o i ^ 2 = 1 := by
  unfold reflectSign
  split <;> simp

theorem coord_zero (h : SignedSymmetry s μ) (u : V) (i : Fin N) :
    expect μ (G.weight s) (s.comp u i) = 0 := by
  apply CharZero.eq_neg_self_iff.mp
  rw [← map_neg]
  apply expect_change G s μ h (Equiv.refl _) (reflectSign i) (reflectSign_sq i)
  intro F hF y
  simp [hF, reflectSign]

theorem coord_pair (h : SignedSymmetry s μ) (o : Fin N) (u v : V) (i j : Fin N) :
    expect μ (G.weight s) (s.comp u i * s.comp v j) =
    if i = j then expect μ (G.weight s) (s.comp u o * s.comp v o) else 0 := by
  split
  next hij =>
    subst j
    apply expect_change G s μ h (Equiv.swap i o) (fun _ => 1) (by simp)
    intro F hF y
    simp [hF]
  next hij =>
    apply CharZero.eq_neg_self_iff.mp
    rw [← map_neg]
    apply expect_change G s μ h (Equiv.refl _) (reflectSign i) (reflectSign_sq i)
    intro F hF y
    simp [hF, reflectSign, Ne.symm hij]

end

theorem letter_real [DecidableEq ι] (G : Graph V E) (s : Spins N V X)
    (μ : Measure X) [IsProbabilityMeasure μ] (h : SignedSymmetry s μ)
    (o : Fin N) (x : ι → V) (v : ι → Fin N → ℝ)
    (hv : ∀ i, v i o = 0) (S : Finset ι) :
    (expect μ (G.weight s) (∏ i ∈ S, letter o (s.comp (x i)) (v i))).im = 0 := by
  obtain ⟨F, hF, hraw⟩ :=
    weighted_change G s μ h (Equiv.refl _) (reflectSign o) (reflectSign_sq o)
  have hletter (i : ι) (y : X) :
      letter o (s.comp (x i)) (v i) (F y) = conj (letter o (s.comp (x i)) (v i) y) := by
    simp only [letter, sub_apply, sum_apply, smul_apply, smul_eq_mul, Spins.comp_apply,
      map_sub, map_sum, map_mul, Complex.conj_ofReal, Complex.conj_I]
    congr 1
    · refine sum_congr rfl fun k _ => ?_
      by_cases hk : k = o
      · subst k
        simp [hv]
      · simp [hF, reflectSign, hk]
    · simp [hF, reflectSign]
  -- The same change of variables fixes the normalizing integral and the numerator.
  have hconj (f : C(X,ℂ)) (hf : ∀ y, f (F y) = conj (f y)) :
      conj (raw μ (G.weight s) f) = raw μ (G.weight s) f := by
    refine Eq.trans ?_ (hraw f).symm
    change conj (∫ y, (G.weight s y : ℂ) * f y ∂μ) = _
    simp only [← integral_conj, map_mul, Complex.conj_ofReal, hf]
  apply Complex.conj_eq_iff_im.mp
  simp only [expect, LinearMap.smul_apply, smul_eq_mul, map_mul, map_inv₀, hconj 1 (by simp)]
  congr 1
  apply hconj
  intro y
  simp only [prod_apply, hletter, map_prod]

end Spin
