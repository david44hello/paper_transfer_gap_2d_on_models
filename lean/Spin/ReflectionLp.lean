-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Spin.L2Approx
public import Spin.ClassMap
public import Spin.LocalForm
@[expose] public section
noncomputable section
open Filter Topology Finset MeasureTheory
open scoped ComplexConjugate
namespace Spin.ReflectionLp

variable {X Y : Type} [MeasurableSpace X] [MeasurableSpace Y]
    {μ : Measure X} {ν : Measure Y}

/-- Composition on L² when the image measure is dominated by the domain measure. -/
def pull (φ : X → Y) (hm : Measurable φ) (hle : μ.map φ ≤ ν) :
    Lp ℂ 2 ν →L[ℂ] Lp ℂ 2 μ := by
  let R : Lp ℂ 2 ν →L[ℝ] Lp ℂ 2 (μ.map φ) :=
    Lp.LpToLpOfMeasureLeSMul ENNReal.one_ne_top (by simpa using hle)
  have hr (f : Lp ℂ 2 ν) : ⇑(R f) =ᵐ[μ.map φ] f :=
    Lp.coeFn_LpToLpOfMeasureLeSMul _ _ f
  let S : Lp ℂ 2 ν →L[ℂ] Lp ℂ 2 (μ.map φ) := {
    toFun := R
    map_add' := R.map_add
    map_smul' := by
      intro c f
      apply Lp.ext
      refine (hr _).trans ?_
      have h := (Measure.absolutelyContinuous_of_le hle).ae_eq (Lp.coeFn_smul c f)
      exact h.trans (((hr f).const_smul c).symm.trans (Lp.coeFn_smul c (R f)).symm)
    cont := R.continuous }
  exact (Lp.compMeasurePreservingₗᵢ ℂ φ (show MeasurePreserving φ μ (μ.map φ)
    from ⟨hm,rfl⟩)).toContinuousLinearMap.comp S

theorem pull_ae (φ : X → Y) (hm : Measurable φ) (hle : μ.map φ ≤ ν)
    {f : Y → ℂ} (hf : MemLp f 2 ν) :
    ⇑(pull φ hm hle (hf.toLp f)) =ᵐ[μ] f ∘ φ := by
  let R : Lp ℂ 2 ν →L[ℝ] Lp ℂ 2 (μ.map φ) :=
    Lp.LpToLpOfMeasureLeSMul ENNReal.one_ne_top (by simpa using hle)
  have hr (g : Lp ℂ 2 ν) : ⇑(R g) =ᵐ[μ.map φ] g :=
    Lp.coeFn_LpToLpOfMeasureLeSMul _ _ g
  have hp : MeasurePreserving φ μ (μ.map φ) := ⟨hm,rfl⟩
  refine (Lp.coeFn_compMeasurePreserving (R (hf.toLp f)) hp).trans ?_
  exact (Measure.tendsto_ae_map hm.aemeasurable).eventually ((hr _).trans
    ((Measure.absolutelyContinuous_of_le hle).ae_eq hf.coeFn_toLp))

variable {N : ℕ}

def sides (μ : ProbabilityMeasure (Config N)) : Measure (FutureSpace N) :=
  (μ : Measure (Config N)).map (pastPart N) + (μ : Measure (Config N)).map (futurePart N)

instance (μ : ProbabilityMeasure (Config N)) : IsFiniteMeasure (sides μ) := by
  unfold sides
  infer_instance

def left (μ : ProbabilityMeasure (Config N)) :
    Lp ℂ 2 (sides μ) →L[ℂ] Lp ℂ 2 (μ : Measure (Config N)) :=
  pull _ (pastPart N).continuous.measurable (le_add_of_nonneg_right bot_le)

def right (μ : ProbabilityMeasure (Config N)) :
    Lp ℂ 2 (sides μ) →L[ℂ] Lp ℂ 2 (μ : Measure (Config N)) :=
  pull _ (futurePart N).continuous.measurable (le_add_of_nonneg_left bot_le)

theorem eval_form (μ : ProbabilityMeasure (Config N)) {f g : FutureSpace N → ℂ}
    (hf : MemLp f 2 (sides μ)) (hg : MemLp g 2 (sides μ)) :
    inner ℂ (left μ (hf.toLp f)) (right μ (hg.toLp g)) =
      ∫ x, conj (f (pastPart N x)) * g (futurePart N x) ∂μ := by
  rw [L2.inner_def]
  refine integral_congr_ae ?_
  have ha : ⇑(left μ (hf.toLp f)) =ᵐ[(μ : Measure (Config N))] f ∘ pastPart N :=
    pull_ae _ (pastPart N).continuous.measurable _ hf
  have hb : ⇑(right μ (hg.toLp g)) =ᵐ[(μ : Measure (Config N))] g ∘ futurePart N :=
    pull_ae _ (futurePart N).continuous.measurable _ hg
  filter_upwards [ha,hb] with x hx hy
  rw [hx, hy, RCLike.inner_apply, mul_comm]
  rfl

def word (w : Future N) : C(FutureSpace N,ℂ) := (w.map (coordF N)).prod

def atom (μ : ProbabilityMeasure (Config N)) (w : Future N) : Lp ℂ 2 (sides μ) :=
  ContinuousMap.toLp 2 (sides μ) ℂ (word w)

theorem word_gram {M : Moments N} (μ : ProbabilityMeasure (Config N)) (hm : HasMoments μ M)
    (w z : Future N) :
    inner ℂ (left μ (atom μ w)) (right μ (atom μ z)) = M (reflect w ++ advance 0 z) := by
  rw [hm]
  have hf (w : Future N) : MemLp (word w) 2 (sides μ) :=
    MemLp.of_bound (word w).continuous.aestronglyMeasurable ‖word w‖
      (ae_of_all _ (word w).norm_coe_le_norm)
  refine (eval_form μ (hf w) (hf z)).trans ?_
  apply integral_congr_ae
  refine ae_of_all _ fun x => ?_
  simp only [word, reflect, advance, List.map_append, List.prod_append, List.map_map,
    Function.comp_def, Nat.cast_zero, add_zero]
  induction w with
  | nil =>
    simp only [List.map_nil, List.prod_nil, one_apply, map_one, one_mul]
    induction z with
    | nil => rfl
    | cons a z ih =>
      rw [List.map_cons, List.prod_cons, mul_apply, ih]
      rfl
  | cons a w ih =>
    rw [List.map_cons, List.prod_cons, mul_apply, map_mul, mul_assoc, ih,
      List.map_cons, List.prod_cons, mul_assoc]
    simp only [coordF, Spins.comp, sphereSites, pastPart, ContinuousMap.coe_mk, Complex.conj_ofReal]
    rfl

end Spin.ReflectionLp
