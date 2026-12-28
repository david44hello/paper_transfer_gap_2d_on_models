-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Spin.Definitions
public import Spin.Imports
@[expose] public section
noncomputable section
open Filter Topology Finset
namespace Spin

open MeasureTheory
open scoped ComplexConjugate
variable {N : ℕ}

theorem local_continuous (g : C(FutureSpace N,ℂ)) (S : Finset (ℕ × ℤ))
    (h : ∀ x y, (∀ p ∈ S, x p = y p) → g x = g y) : Local g :=
  ⟨g.continuous.measurable, ⟨‖g‖, g.norm_coe_le_norm⟩, S, h⟩

theorem local_diff {f g : FutureSpace N → ℂ} (hf : Local f) (hg : Local g) :
    Local (f - g) := by
  obtain ⟨hm,⟨A,hA⟩,S,hs⟩ := hf
  obtain ⟨hn,⟨B,hB⟩,T,ht⟩ := hg
  exact ⟨hm.sub hn, ⟨A+B,fun y => (norm_sub_le _ _).trans (add_le_add (hA y) (hB y))⟩,
    S ∪ T, fun y z h => congrArg₂ (· - ·)
      (hs y z fun p hp => h p (mem_union_left _ hp))
      (ht y z fun p hp => h p (mem_union_right _ hp))⟩

theorem local_word (w : Future N) :
    Local ((w.map (coordF N)).prod : C(FutureSpace N,ℂ)) := by
  refine local_continuous _ (w.map Prod.fst).toFinset ?_
  intro x y he
  induction w with
  | nil => simp
  | cons a w ih =>
    have h := he a.1 (by simp)
    have h' := ih (fun p hp => he p (by
      simp only [List.map_cons, List.toFinset_cons]
      exact mem_insert_of_mem hp))
    rw [List.map_cons, List.prod_cons, mul_apply, mul_apply, h']
    have ha : coordF N a x = coordF N a y :=
      congrArg (fun z => (sphereCoord N a.2 z : ℂ)) h
    rw [ha]

namespace LocalCompletion
variable {M : Moments N} {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    {P : Transfer M H} (B : LocalCompletion P)

theorem span_image (g : C(FutureSpace N,ℂ))
    (hg : g ∈ Submodule.span ℂ (Set.range fun w : Future N => (w.map (coordF N)).prod)) :
    Local g ∧ B.q g ∈ Submodule.span ℂ (Set.range P.v) := by
  induction hg using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨w,rfl⟩ := hx
    exact ⟨local_word w, by rw [B.words]; exact Submodule.subset_span ⟨w,rfl⟩⟩
  | zero =>
    exact ⟨local_continuous 0 ∅ fun _ _ _ => rfl, by
      change B.q 0 ∈ _
      rw [B.zero]
      exact Submodule.zero_mem _⟩
  | add x y _ _ hx hy =>
    constructor
    · obtain ⟨S,hS⟩ := hx.1.2.2
      obtain ⟨T,hT⟩ := hy.1.2.2
      refine local_continuous _ (S ∪ T) ?_
      intro u v h
      exact congrArg₂ (· + ·) (hS u v fun p hp => h p (mem_union_left _ hp))
        (hT u v fun p hp => h p (mem_union_right _ hp))
    · change B.q ((x : FutureSpace N → ℂ) + y) ∈ _
      rw [B.add _ _ hx.1 hy.1]
      exact Submodule.add_mem _ hx.2 hy.2
  | smul a x _ hx =>
    constructor
    · obtain ⟨S,hS⟩ := hx.1.2.2
      exact local_continuous _ S fun u v h => congrArg (a • ·) (hS u v h)
    · change B.q (a • (x : FutureSpace N → ℂ)) ∈ _
      rw [B.smul _ _ hx.1]
      exact Submodule.smul_mem _ a hx.2

def marginals : Measure (FutureSpace N) :=
  (B.μ : Measure (Config N)).map (pastPart N) + (B.μ : Measure (Config N)).map (futurePart N)

instance : IsFiniteMeasure B.marginals := by unfold marginals; infer_instance

private theorem local_integrable {f : FutureSpace N → ℂ} (hf : Local f)
    (g : C(Config N,FutureSpace N)) :
    Integrable (fun x => ‖f (g x)‖ ^ 2) (B.μ : Measure (Config N)) := by
  obtain ⟨hm,⟨C,hC⟩,_⟩ := hf
  apply (integrable_const (μ := (B.μ : Measure (Config N))) (C^2)).mono'
    (((hm.comp g.continuous.measurable).norm.pow_const (2 : ℕ)).aestronglyMeasurable)
  exact Eventually.of_forall fun x => by
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
    exact pow_le_pow_left₀ (norm_nonneg _) (hC _) _

theorem class_bound {f : FutureSpace N → ℂ} (hf : Local f) :
    ‖B.q f‖ ^ 2 ≤ ∫ y, ‖f y‖ ^ 2 ∂B.marginals := by
  have hm := hf.1.norm.pow_const (2 : ℕ)
  have hi := B.local_integrable hf (pastPart N)
  have hj := B.local_integrable hf (futurePart N)
  have hi' := hi
  have hj' := hj
  rw [marginals, integral_add_measure, integral_map (pastPart N).continuous.measurable.aemeasurable hm.aestronglyMeasurable,
    integral_map (futurePart N).continuous.measurable.aemeasurable hm.aestronglyMeasurable, ← integral_add hi hj]
  · rw [← inner_self_eq_norm_sq (𝕜 := ℂ)]
    change (inner ℂ (B.q f) (B.q f)).re ≤ _
    rw [B.form f f hf hf]
    refine (Complex.re_le_norm _).trans (norm_integral_le_of_norm_le (hi.add hj) ?_)
    refine Eventually.of_forall fun x => ?_
    simp only [norm_mul, RCLike.norm_conj]
    nlinarith [sq_nonneg (‖f (pastPart N x)‖ - ‖f (futurePart N x)‖),
      sq_nonneg ‖f (pastPart N x)‖, sq_nonneg ‖f (futurePart N x)‖]
  · exact (integrable_map_measure hm.aestronglyMeasurable (pastPart N).continuous.measurable.aemeasurable).mpr hi'
  · exact (integrable_map_measure hm.aestronglyMeasurable (futurePart N).continuous.measurable.aemeasurable).mpr hj'

end LocalCompletion
end Spin
