-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Spin.SiteAverage
public import Spin.SiteGram
public import Spin.SiteSplit
public import Spin.BondExpansion
public import Spin.GramSpace
@[expose] public section
noncomputable section
open Filter Topology Finset
namespace Spin

open MeasureTheory Bond
open scoped ComplexConjugate
namespace SiteCut
variable {k N : ℕ} [NeZero N] {I : Type} [Fintype I]

private theorem not_in_pos (k t : ℕ) (u : ℤ) (ht : t < k+2) :
    wrap k (-(t : ℤ),u) ∉ posSide k := by
  simp only [wrap, posSide, mem_filter, mem_univ, true_and, Int.cast_neg, Int.cast_natCast]
  have hval := ZMod.val_natCast_of_lt (show t < 2*k+4 by omega)
  by_cases h : (t : ZMod (2*k+4)) = 0
  · simp [h]
  have : NeZero (t : ZMod (2*k+4)) := ⟨h⟩
  rw [ZMod.val_neg_of_ne_zero, hval]
  omega

omit [NeZero N] in
private theorem eval_dep (w : Future N) (hw : ∀ a ∈ w, a.1.1 < k+2)
    (x y : Vertex k → UnitSpin N) (he : ∀ i, i ∉ posSide k → x i = y i) :
    evalWord k (reflect w) x = evalWord k (reflect w) y := by
  induction w with
  | nil => simp [reflect, evalWord]
  | cons a w ih =>
    obtain ⟨ha,hw⟩ := List.forall_mem_cons.mp hw
    have hh := ih hw
    simp only [evalWord,reflect,List.map_cons,List.prod_cons,mul_apply] at hh ⊢
    rw [hh]
    simp only [Spins.comp_apply, sphereSites, productSpins, ContinuousMap.coe_mk]
    rw [he _ (not_in_pos k _ _ ha)]

omit [NeZero N] in
private theorem eval_flip (w : Future N) (x : Vertex k → UnitSpin N) :
    evalWord k (reflect w) (x ∘ flip k) = evalWord k (advance 0 w) x := by
  induction w with
  | nil => simp [reflect,advance,evalWord]
  | cons a w ih =>
    simp only [evalWord,reflect,advance,List.map_cons,List.prod_cons,mul_apply] at ih ⊢
    rw [ih]
    simp [Spins.comp_apply, sphereSites, productSpins, flip, wrap]

theorem site_test {β : ℝ} (hβ : 0 < β) (w : I → Future N) (c : I → ℂ)
    (hw : ∀ i, ∀ a ∈ w i, a.1.1 < k + 2) :
    let m := finiteMom (torus k β hβ) (sphereSites N (Vertex k))
        (productLaw (Vertex k) (sphereLaw N)) (wrap k)
    let z := ∑ i, ∑ j, (conj (c i) * c j) * m (reflect (w i) ++ advance 0 (w j))
    0 ≤ z.re ∧ z.im = 0 := by
  let L := wave k (fun i => reflect (w i)) c
  let R := wave k (fun i => advance 0 (w i)) c
  let W := (torus k β hβ).weight (sphereSites N (Vertex k))
  let μ := productLaw (Vertex k) (sphereLaw N)
  let F : C(Vertex k → UnitSpin N,ℂ) :=
    ⟨fun x => L x * (Real.exp (partialEnergy β x) : ℂ), by fun_prop⟩
  have hF (x y : Vertex k → UnitSpin N) (he : ∀ i, i ∉ posSide k → x i = y i) :
      F x = F y := by
    have hl : L x = L y := by
      simp only [L, wave, sum_apply, smul_apply]
      exact sum_congr rfl fun i _ => congrArg (c i • ·) (eval_dep (w i) (hw i) x y he)
    simp only [F, ContinuousMap.coe_mk, hl, partial_dep β x y he]
  have hR (x : Vertex k → UnitSpin N) : L (x ∘ flip k) = R x := by
    simp only [L, R, wave, sum_apply, smul_apply, eval_flip]
  have hid : raw μ W (star L * R) = ∫ x, conj (F x) * F (x ∘ flip k) ∂μ := by
    apply integral_congr_ae
    refine Eventually.of_forall fun x => ?_
    change (W x : ℂ) * (conj (L x) * R x) = _
    rw [show W x = _ from weight_split hβ x]
    simp only [F, ContinuousMap.coe_mk, map_mul, Complex.conj_ofReal, hR, Complex.ofReal_mul]
    ring
  have hpos := site_average (sphereLaw N) _ _ (disjoint k) (flip k) flip_flip flip_mem flip_fixed F hF
  have hq : 0 ≤ (raw μ W (star L * R)).re ∧ (raw μ W (star L * R)).im = 0 := by
    rw [hid]
    exact hpos
  have hz : raw μ W 1 = Complex.ofReal (∫ x, W x ∂μ) := by
    change (∫ x, (W x : ℂ) * (1 : ℂ) ∂μ) = _
    simp only [mul_one, integral_complex_ofReal]
  have hi : (expect μ W (star L * R)).im = 0 := by
    change ((raw μ W 1)⁻¹ * raw μ W (star L * R)).im = 0
    rw [hz, ← Complex.ofReal_inv, Complex.mul_im, hq.2, Complex.ofReal_im, mul_zero, zero_mul, zero_add]
  have h := And.intro (expect_re_nonneg μ W ((torus k β hβ).pos _) hq.1) hi
  unfold L R at h
  rw [wave_expand] at h
  exact h

theorem site_completion {M : Moments N} {β : ℝ} (hβ : 0 < β) (L : SquareLimit M hβ) :
    ∃ (H : Type) (_ : NormedAddCommGroup H) (_ : InnerProductSpace ℂ H) (_ : CompleteSpace H),
      Nonempty (WordSpace M H) := by
  obtain ⟨hs,hp⟩ := site_gram_limit hβ L fun _ _ w c _ hw => site_test hβ w c hw
  exact wordSpace_of_reflectionPositive M hs hp

end SiteCut
end Spin
