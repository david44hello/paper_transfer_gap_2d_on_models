-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Spin.Construction
public import Spin.PlaneMeasure
public import Spin.LocalAction
public import Spin.CompletionBridge
@[expose] public section
noncomputable section
open Filter Topology Finset MeasureTheory
namespace Spin

open ReflectionLp
variable {N : ℕ}

/-- Change the sites read by a local function by one step in time. -/
def nextSlice (N : ℕ) : C(FutureSpace N,FutureSpace N) :=
  ⟨fun x p => x (p.1+1,p.2), continuous_pi fun _ => continuous_apply _⟩

/-- Apply the same orthogonal matrix to every spin of a configuration. -/
def turnSpins (g : SpinMatrix N) (hg : Orthogonal g) : C(FutureSpace N,FutureSpace N) := by
  let e := orthoIsometry g hg
  have hc : Continuous (sphereAction e) :=
    (e.continuous.comp continuous_subtypeVal).subtype_mk _
  exact ⟨fun x p => sphereAction e (x p), continuous_pi fun p => hc.comp (continuous_apply p)⟩

private theorem next_local {f : FutureSpace N → ℂ} (h : Local f) :
    Local (f ∘ nextSlice N) := by
  obtain ⟨hm,⟨D,hD⟩,S,hS⟩ := h
  refine ⟨hm.comp (nextSlice N).continuous.measurable,⟨D,fun _ => hD _⟩,
    S.image (fun p => (p.1+1,p.2)),fun x y he => hS _ _ fun p hp => ?_⟩
  exact he _ (mem_image_of_mem _ hp)

private theorem turn_local {f : FutureSpace N → ℂ} (h : Local f)
    (g : SpinMatrix N) (hg : Orthogonal g) : Local (f ∘ turnSpins g hg) := by
  obtain ⟨hm,⟨D,hD⟩,S,hS⟩ := h
  refine ⟨hm.comp (turnSpins g hg).continuous.measurable,⟨D, fun _ => hD _⟩,
    S,fun x y he => hS _ _ fun p hp => ?_⟩
  exact congrArg (sphereAction (orthoIsometry g hg)) (he p hp)

variable {M : Moments N} {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    {P : Transfer M H}

private theorem turn_word (g : SpinMatrix N) (hg : Orthogonal g)
    (w : Future N) (R : C(FutureSpace N,ℂ) →ₗ[ℂ] H) :
    rotateWord g w (fun t => R (word t)) = R ((word w).comp (turnSpins g hg)) := by
  have hF (p) (i) (x) : coordF N (p,i) (turnSpins g hg x) =
      ∑ j, (g i j : ℂ) * coordF N (p,j) x := by
    change ((∑ j, g i j * (x p).val j : ℝ) : ℂ) =
      ∑ j, (g i j : ℂ) * ((x p).val j : ℂ)
    simp only [Complex.ofReal_sum, Complex.ofReal_mul]
  induction w generalizing R with
  | nil =>
    rw [rotateWord]
    congr 1
  | cons a w ih =>
    have hc (i : Fin N) (t : Future N) :
        word ((a.1,i) :: t) = coordF N (a.1,i) * word t := by simp [word]
    rw [rotateWord, show word (a :: w) = coordF N (a.1,a.2) * word w from hc a.2 w]
    calc
      _ = ∑ j, (g a.2 j : ℂ) • R (coordF N (a.1,j) * (word w).comp (turnSpins g hg)) := by
        apply sum_congr rfl
        intro j _
        simp_rw [hc]
        exact congrArg ((g a.2 j : ℂ) • ·) (ih (R.comp (LinearMap.mulLeft ℂ (coordF N (a.1,j)))))
      _ = _ := by
        simp_rw [← map_smul, ← map_sum]
        congr 1
        apply ContinuousMap.ext
        intro x
        simp only [sum_apply,smul_apply,smul_eq_mul,mul_apply,ContinuousMap.comp_apply,hF,
          Finset.sum_mul,mul_assoc]

variable [CompleteSpace H]

/-- The action on words determines both operators on bounded measurable local classes. -/
theorem local_actions (B : LocalCompletion P) (C : Completion P)
    (f : FutureSpace N → ℂ) (hf : Local f) :
    P.T (B.q f) = B.q (f ∘ nextSlice N) ∧
      ∀ g (hg : Orthogonal g), P.act g (B.q f) = B.q (f ∘ turnSpins g hg) := by
  constructor
  · refine action B C P.T (nextSlice N) ?_ f hf (next_local hf)
    intro R hr w
    rw [time_word C w, ← hr]
    congr 1
    ext1 x
    induction w with
    | nil => rfl
    | cons a w ih =>
      change coordF N ((a.1.1+1,a.1.2),a.2) x * word (forward w) x =
        coordF N a (nextSlice N x) * ((word w).comp (nextSlice N)) x
      rw [ih]
      rfl
  · intro g hg
    refine action B C (P.act g).toContinuousLinearEquiv.toContinuousLinearMap
      (turnSpins g hg) ?_ f hf (turn_local hf g hg)
    intro R hr w
    change P.act g (P.v w) = _
    rw [P.pullback g hg, ← turn_word]
    simp_rw [hr]

/-- Sections 1 and 3, with no literature hypotheses. For N ≥ 3 at every
positive inverse temperature, periodic moment limits exist. For each such
limit a probability law realizes its moments. For every law realizing them
the reflection construction on bounded local functions gives a transfer
operator and orthogonal substitutions on the same completion. -/
theorem periodic_local_realization (N : ℕ) [NeZero N] (hN : 3 ≤ N) (β : ℝ) (hβ : 0 < β) :
    (∃ M : Moments N, SquareLimit M hβ) ∧
    ∀ M : Moments N, SquareLimit M hβ →
      (∃ μ : ProbabilityMeasure (Config N), HasMoments μ M) ∧
      ∀ μ : ProbabilityMeasure (Config N), HasMoments μ M →
        ∃ (H : Type) (_ : NormedAddCommGroup H) (_ : InnerProductSpace ℂ H) (_ : CompleteSpace H)
          (P : Transfer M H) (B : LocalCompletion P),
          B.μ = μ ∧ Nonempty (Completion P) ∧ Dense ((Submodule.span ℂ (Set.range P.v)) : Set H) ∧
          ∀ f, Local f → P.T (B.q f) = B.q (f ∘ nextSlice N) ∧
            ∀ g (hg : Orthogonal g), P.act g (B.q f) = B.q (f ∘ turnSpins g hg) := by
  obtain ⟨hex, hP⟩ := periodic_realization N hN β hβ
  refine ⟨hex, fun M L => ⟨plane_measure hβ L, fun μ hm => ?_⟩⟩
  obtain ⟨H,ng,ip,cs,P,⟨C⟩⟩ := hP M L
  obtain ⟨B,hB⟩ := local_classes μ P hm C
  obtain ⟨hd,hc⟩ := bounded_local_completion hβ L P B
  exact ⟨H,ng,ip,cs,P,B,hB,hc,hd,local_actions B C⟩

end Spin
