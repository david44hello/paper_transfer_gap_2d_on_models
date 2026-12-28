-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Spin.ReflectionLp
public import Spin.Inputs.Published
@[expose] public section
noncomputable section
open Filter Topology Finset MeasureTheory
open scoped ComplexConjugate
namespace Spin.ReflectionLp

variable {N : ℕ} {M : Moments N} {H : Type} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H]
    (μ : ProbabilityMeasure (Config N)) (P : Transfer M H)

theorem wordLp_dense (ν : Measure (FutureSpace N)) [IsFiniteMeasure ν] :
    DenseRange (Finsupp.linearCombination ℂ
      (fun w : Future N => ContinuousMap.toLp 2 ν ℂ (word w))) := by
  let W := Finsupp.linearCombination ℂ (@word N)
  have hd : DenseRange W := by
    change Dense ((LinearMap.range W) : Set C(FutureSpace N,ℂ))
    unfold W
    rw [Finsupp.range_linearCombination]
    exact future_words_dense N
  let T := ContinuousMap.toLp 2 ν ℂ (E := ℂ)
  have hT : DenseRange T := ContinuousMap.toLp_denseRange ℂ ν ℂ ENNReal.ofNat_ne_top
  have he : (Finsupp.linearCombination ℂ (fun w => T (word w)) : (Future N →₀ ℂ) → Lp ℂ 2 ν) =
      T ∘ W := by
    funext c
    simp only [W, Finsupp.linearCombination_apply, Finsupp.sum, Function.comp_apply, map_sum, map_smul]
  rw [he]
  exact hT.comp hd T.continuous

omit [CompleteSpace H] in
private theorem sum_gram (hm : HasMoments μ M) (a b : Future N →₀ ℂ) :
    let V := Finsupp.linearCombination ℂ P.v
    let E := Finsupp.linearCombination ℂ (atom μ)
    inner ℂ (V a) (V b) = inner ℂ (left μ (E a)) (right μ (E b)) := by
  have hw (w z : Future N) : inner ℂ (P.v w) (P.v z) =
      inner ℂ (left μ (atom μ w)) (right μ (atom μ z)) := by
    rw [word_gram μ hm]
    simpa using P.reflect_form w z 0
  simp only [Finsupp.linearCombination_apply, Finsupp.sum, map_sum, map_smul,
    sum_inner, inner_sum, inner_smul_left, inner_smul_right, hw]

/-- The word map extends to the whole L² space for the sum of both marginals.
Both sides of the reflection identity extend continuously in the two arguments. -/
theorem extend_class (hm : HasMoments μ M) :
    ∃ Q : Lp ℂ 2 (sides μ) →L[ℂ] H, (∀ w, Q (atom μ w) = P.v w) ∧
      ∀ f g, inner ℂ (Q f) (Q g) = inner ℂ (left μ f) (right μ g) := by
  let V := Finsupp.linearCombination ℂ P.v
  let E := Finsupp.linearCombination ℂ (atom μ)
  have hd : DenseRange E := wordLp_dense (sides μ)
  have hb (c : Future N →₀ ℂ) :
      ‖V c‖ ≤ Real.sqrt (‖left μ‖ * ‖right μ‖) * ‖E c‖ := by
    refine le_of_sq_le_sq ?_ (by positivity)
    rw [mul_pow, Real.sq_sqrt (by positivity), ← inner_self_eq_norm_sq (𝕜 := ℂ),
      inner_self_re_eq_norm, show inner ℂ (V c) (V c) = inner ℂ (left μ (E c))
        (right μ (E c)) from sum_gram μ P hm c c]
    refine (norm_inner_le_norm _ _).trans ?_
    rw [sq, mul_mul_mul_comm]
    exact mul_le_mul ((left μ).le_opNorm _) ((right μ).le_opNorm _)
      (norm_nonneg _) (by positivity)
  let Q := V.extendOfNorm E
  have he (c : Future N →₀ ℂ) : Q (E c) = V c :=
    LinearMap.extendOfNorm_eq hd ⟨_, hb⟩ c
  refine ⟨Q, fun w => ?_, ?_⟩
  · simpa only [V, E, Finsupp.linearCombination_single, one_smul] using he (Finsupp.single w 1)
  refine isClosed_property2 hd ?_ ?_
  · exact isClosed_eq ((Q.continuous.comp continuous_fst).inner
      (Q.continuous.comp continuous_snd))
      (((left μ).continuous.comp continuous_fst).inner ((right μ).continuous.comp continuous_snd))
  · intro a b
    rw [he, he]
    exact sum_gram μ P hm a b

theorem local_mem {f : FutureSpace N → ℂ} (hf : Local f) : MemLp f 2 (sides μ) := by
  obtain ⟨h,⟨B,hB⟩,_⟩ := hf
  exact MemLp.of_bound h.aestronglyMeasurable B (ae_of_all _ hB)

private theorem local_add {f g : FutureSpace N → ℂ} (hf : Local f) (hg : Local g) :
    Local (f + g) := by
  obtain ⟨hm,⟨A,hA⟩,S,hs⟩ := hf
  obtain ⟨hn,⟨B,hB⟩,T,ht⟩ := hg
  exact ⟨hm.add hn, ⟨A+B,fun y => (norm_add_le _ _).trans (add_le_add (hA y) (hB y))⟩,
    S ∪ T, fun y z h => congrArg₂ (· + ·)
      (hs y z fun p hp => h p (mem_union_left _ hp))
      (ht y z fun p hp => h p (mem_union_right _ hp))⟩

private theorem local_smul (a : ℂ) {f : FutureSpace N → ℂ} (hf : Local f) : Local (a • f) := by
  obtain ⟨hm,⟨A,hA⟩,S,hs⟩ := hf
  refine ⟨hm.const_smul a, ⟨‖a‖*A,fun y => ?_⟩, S, fun y z h => congrArg (a • ·) (hs y z h)⟩
  rw [Pi.smul_apply, norm_smul]
  exact mul_le_mul_of_nonneg_left (hA _) (norm_nonneg _)

/-- The reflection form on bounded measurable local observables has the same
completion as the word construction, for every law with the given moments. -/
theorem local_classes (hm : HasMoments μ M) (C : Completion P) :
    ∃ B : LocalCompletion P, B.μ = μ := by
  classical
  obtain ⟨Q,hw,hform⟩ := extend_class μ P hm
  let q (f : FutureSpace N → ℂ) := if h : MemLp f 2 (sides μ) then Q (h.toLp f) else 0
  have hq {f : FutureSpace N → ℂ} (h : MemLp f 2 (sides μ)) : q f = Q (h.toLp f) :=
    dite_eq_left h
  have hz : q 0 = 0 := by rw [hq (MemLp.zero ..), MemLp.toLp_zero, map_zero]
  have ha (f g) (hf : Local f) (hg : Local g) : q (f + g) = q f + q g := by
    rw [hq ((local_mem μ hf).add (local_mem μ hg)), MemLp.toLp_add, map_add,
      hq (local_mem μ hf), hq (local_mem μ hg)]
  have hs (a : ℂ) (f) (hf : Local f) : q (a • f) = a • q f := by
    rw [hq ((local_mem μ hf).const_smul a), MemLp.toLp_const_smul, map_smul,
      hq (local_mem μ hf)]
  have hv (w : Future N) : q (word w) = P.v w := by
    exact (hq (local_mem μ (local_word w))).trans (hw w)
  refine ⟨⟨μ, hm, q, hz, ha, hs, ?_, ?_, hv⟩, rfl⟩
  · intro f g hf hg
    rw [hq (local_mem μ hf), hq (local_mem μ hg), hform]
    exact eval_form μ _ _
  · apply C.words.mono
    intro v h
    change v ∈ Submodule.span ℂ (Set.range P.v) at h
    induction h using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨w,rfl⟩ := hx
      exact ⟨word w,local_word w,hv w⟩
    | zero => exact ⟨0,local_continuous 0 ∅ fun _ _ _ => rfl,hz⟩
    | add x y _ _ hx hy =>
      obtain ⟨f,hf,rfl⟩ := hx
      obtain ⟨g,hg,rfl⟩ := hy
      exact ⟨f+g,local_add hf hg,ha f g hf hg⟩
    | smul a x _ hx =>
      obtain ⟨f,hf,rfl⟩ := hx
      exact ⟨a • f,local_smul a hf,hs a f hf⟩

end Spin.ReflectionLp
