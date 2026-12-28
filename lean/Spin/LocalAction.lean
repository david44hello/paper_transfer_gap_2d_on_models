-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Spin.LocalConstruction
public import Spin.RotateFinite
@[expose] public section
noncomputable section
open Filter Topology Finset MeasureTheory
namespace Spin.ReflectionLp

variable {N : ℕ} {M : Moments N} {H : Type} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] {P : Transfer M H}

theorem word_ext (C : Completion P) {x y : H}
    (h : ∀ w, inner ℂ (P.v w) x = inner ℂ (P.v w) y) : x = y := by
  apply ext_inner_left ℂ
  have hd : DenseRange (Finsupp.linearCombination ℂ P.v) := by
    change Dense ((LinearMap.range (Finsupp.linearCombination ℂ P.v)) : Set H)
    rw [Finsupp.range_linearCombination]
    exact C.words
  refine isClosed_property hd (isClosed_eq (by fun_prop) (by fun_prop)) ?_
  intro a
  simp only [Finsupp.linearCombination_apply, Finsupp.sum, sum_inner, inner_smul_left, h]

theorem time_word (C : Completion P) (w : Future N) :
    P.T (P.v w) = P.v (forward w) := by
  apply word_ext C
  intro z
  have h : advance 0 (forward w) = advance 1 w := by
    simp [forward, advance, Function.comp_def]
  simpa [h] using
    (P.reflect_form z w 1).trans ((congrArg (fun a => M (reflect z ++ a)) h.symm).trans
      (P.reflect_form z (forward w) 0).symm)

private theorem pull_mem {μ ν : Measure (FutureSpace N)} (φ : C(FutureSpace N,FutureSpace N))
    (h : μ.map φ ≤ ν) {f : FutureSpace N → ℂ} (hf : MemLp f 2 ν)
    (hg : MemLp (f ∘ φ) 2 μ) :
    pull φ φ.continuous.measurable h (hf.toLp f) = hg.toLp (f ∘ φ) :=
  Lp.ext ((pull_ae _ _ h hf).trans hg.coeFn_toLp.symm)

variable [CompleteSpace H]

/-- A continuous substitution known on words also acts on bounded local
classes. Approximate simultaneously before and after the substitution. -/
theorem action (B : LocalCompletion P) (C : Completion P)
    (A : H →L[ℂ] H) (φ : C(FutureSpace N,FutureSpace N))
    (ha : ∀ R : C(FutureSpace N,ℂ) →ₗ[ℂ] H, (∀ w, R (word w) = P.v w) →
      ∀ w, A (P.v w) = R ((word w).comp φ))
    (f : FutureSpace N → ℂ) (hf : Local f) (hg : Local (f ∘ φ)) :
    A (B.q f) = B.q (f ∘ φ) := by
  let μ := sides B.μ
  let ν := μ + μ.map φ
  have : IsFiniteMeasure ν := by unfold ν μ; infer_instance
  obtain ⟨Q, hw, hi⟩ := extend_class B.μ P B.moments
  have he (f : FutureSpace N → ℂ) (hf : Local f) : B.q f = Q ((local_mem B.μ hf).toLp f) := by
    apply word_ext C
    intro w
    rw [← B.words w, B.form _ _ (local_word w) hf, B.words, ← hw w, hi]
    exact (eval_form B.μ (local_mem B.μ (local_word w)) (local_mem B.μ hf)).symm
  let e := ContinuousMap.id (FutureSpace N)
  have h₁ : μ.map e ≤ ν := by
    change μ.map id ≤ _
    rw [Measure.map_id]
    exact le_add_of_nonneg_right bot_le
  have h₂ : μ.map φ ≤ ν := le_add_of_nonneg_left bot_le
  let U := pull _ e.continuous.measurable h₁
  let V := pull _ φ.continuous.measurable h₂
  let T := ContinuousMap.toLp 2 μ ℂ (E := ℂ)
  let R := Q.toLinearMap.comp T.toLinearMap
  have hA (w : Future N) :
      A (Q (U (ContinuousMap.toLp 2 ν ℂ (word w)))) =
        Q (V (ContinuousMap.toLp 2 ν ℂ (word w))) := by
    have hc (u : C(FutureSpace N,ℂ)) (ρ : Measure (FutureSpace N)) [IsFiniteMeasure ρ] :
        MemLp u 2 ρ := MemLp.of_bound u.continuous.aestronglyMeasurable ‖u‖
          (ae_of_all _ u.norm_coe_le_norm)
    have hu : U (ContinuousMap.toLp 2 ν ℂ (word w)) = atom B.μ w :=
      pull_mem e h₁ (hc _ ν) (hc (word w) μ)
    have hv : V (ContinuousMap.toLp 2 ν ℂ (word w)) = T ((word w).comp φ) :=
      pull_mem φ h₂ (hc _ ν) (hc ((word w).comp φ) μ)
    rw [hu, hv, hw]
    exact ha R hw w
  have hall (g : Lp ℂ 2 ν) : A (Q (U g)) = Q (V g) := by
    refine (wordLp_dense ν).induction_on g (isClosed_eq (by fun_prop) (by fun_prop)) ?_
    intro a
    simp only [Finsupp.linearCombination_apply, Finsupp.sum, map_sum, map_smul, hA]
  have hm : MemLp f 2 ν := by
    obtain ⟨D,hD⟩ := hf.2.1
    exact MemLp.of_bound hf.1.aestronglyMeasurable D (ae_of_all _ hD)
  rw [he _ hf, he _ hg]
  exact (congrArg (fun x => A (Q x)) (pull_mem e h₁ hm (local_mem B.μ hf)).symm).trans
    ((hall (hm.toLp f)).trans (congrArg Q (pull_mem φ h₂ hm (local_mem B.μ hg))))

end Spin.ReflectionLp
