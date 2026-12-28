-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Spin.Inputs.Published
public import Spin.GibbsInputs
public import Spin.BoxSpec
public import Spin.FreeAudit
@[expose] public section
noncomputable section
open Filter Topology Finset
namespace Spin

open MeasureTheory
variable {N : ℕ} [NeZero N] {M : Moments N} {β : ℝ}

omit [NeZero N] in
private theorem dot_moments (μ : ProbabilityMeasure (Config N)) (h : HasMoments μ M)
    (n : ℕ) :
    (∫ x, dotTest N n x ∂μ) = ∑ i : Fin N, (M [((0,0),i),((n,0),i)]).re := by
  let f (i : Fin N) (x : Config N) := sphereCoord N i (x (0,0)) * sphereCoord N i (x (n,0))
  have hi (i : Fin N) : Integrable (f i) (μ : Measure (Config N)) := by
    have hc : Continuous (f i) := by unfold f; fun_prop
    exact hc.integrable_of_hasCompactSupport (.of_compactSpace _)
  change (∫ x, ∑ i, f i x ∂μ) = _
  rw [integral_finsetSum _ (fun i _ => hi i)]
  apply sum_congr rfl
  intro i _
  rw [h]
  simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one,
    ← Complex.ofReal_mul, integral_complex_ofReal, Complex.ofReal_re]
  rfl

private theorem exists_kernel (N : ℕ) [NeZero N] (β : ℝ) :
    ∃ K, GibbsKernel (N := N) β K := by
  choose K hK using fun d (f : C(Config N,ℝ)) =>
    exists_continuous_resampling d (sphereLaw N) (localWeight (interaction N β) d) f
      (localWeight_pos _ _)
  exact ⟨K,hK⟩

private def free_model (K : Finset Site → C(Config N,ℝ) → C(Config N,ℝ))
    (hk : GibbsKernel β K) :
    FreeModel (ProbabilityMeasure (Config N)) C(Config N,ℝ) (Finset Site) :=
  FreeModel.ofProbability (fun a => a) translateConfig shiftTest
    (fun a => by
      ext x
      change a (translateConfig (0 : Site) x) = a x
      congr 1
      ext i
      simp)
    (fun p u a => by
      ext x
      change a (translateConfig u (translateConfig p x)) = a (translateConfig (p + u) x)
      congr 1
      funext i
      simp [add_assoc])
    (fun _ _ => rfl) K (dotTest N)
    (fun n => gibbsLaw (Measure.infinitePi (fun _ : Site => sphereLaw N))
      (freeWeight (interaction N β) n) (freeWeight_pos _ _))
    (fun d _ => neighborhood d)
    (fun n _ p d a hp => box_condition (sphereLaw N) (interaction N β)
      n p d a (K d a) hp (hk d a))

/-- Apply the translated-square limit argument to the actual uniform
sphere law. The conditional kernels and uniform translation averages
are constructed before the two literature inputs are used. -/
theorem free_application (hb : BarezSquare β M) (hc : FreeDecay N β) : ThreeInputs M := by
  obtain ⟨K,hk⟩ := exists_kernel N β
  obtain ⟨μ,hm,hs,hu⟩ := hb K hk
  let B := free_model K hk
  let W : FreePresentation M := {
    K := ProbabilityMeasure (Config N)
    A := C(Config N,ℝ)
    D := Finset Site
    F := B.toFreeBoxes
    μ := μ
    gibbs := hs
    dot_spec := dot_moments μ hm }
  refine ⟨W, ?_, B.classicalON_of_pair ?_⟩
  · intro a b ha hb'
    exact (hu _ ha).symm.trans (hu _ hb')
  obtain ⟨C,q,hC,hq,hq1,hbnd⟩ := hc
  refine ⟨C,q,hC,hq,hq1,?_⟩
  intro n h p hp hq'
  let w := freeWeight (interaction N β) n
  refine le_trans (le_of_eq (gibbs_expect
    (Measure.infinitePi (fun _ : Site => sphereLaw N)) w (freeWeight_pos _ _)
    (shiftTest p (dotTest N h)))) ?_
  exact hbnd n h p hp hq'

end Spin
