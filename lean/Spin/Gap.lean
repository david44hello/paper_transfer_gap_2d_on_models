-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Spin.Axial
public import Spin.TorusLimit
public import Spin.Rotation
public import Spin.FreeLimit
public import Spin.FromSpan
public import Spin.FactorLimit
public import Spin.ProbeLimit
public import Spin.Inputs.Published
public import Spin.Law
@[expose] public section
noncomputable section
open Filter Topology Finset
namespace Spin

variable {N : ℕ} {M : Moments N} {o : Fin N} {β : ℝ}
  {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

private theorem three_lt {r : ℝ} (F : PlaneFacts M o β) (h : Rate M o r)
    (a : ThreeInputs M) : r < 1 := by
  obtain ⟨W,hu,hc⟩ := a
  obtain ⟨C,q,hC,hq,hq1,hb⟩ := free_limit W.F W.μ W.gibbs hu hc
  refine lt_of_le_of_lt (root_decay_le _ _ _ _ hC hq (fun n => (h.positive n).le) h.root ?_) hq1
  intro n
  have he (i : Fin N) : (M [((0,0),i),((n,0),i)]).re = axial M o n := by
    rw [F.iso _ _ i i, ite_eq_left rfl]
    rfl
  have h' := hb n
  rw [W.dot_spec] at h'
  simp only [he, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul] at h'
  exact (le_mul_of_one_le_left (h.positive n).le (by exact_mod_cast Fin.pos o)).trans h'

private theorem inv_lower (P : Transfer M H) (F : PlaneFacts M o β)
    (hc : CovBound M o) {r : ℝ} (h : Rate M o r) (hr : r < 1) :
    r ^ 2 ≤ P.invNorm := by
  have hb := F.spatial_bound (time_bound F P h)
  refine probe_lower P.T P.invariant P.inv_inv (probe P.e P.v) P.probe_mem N
    (Fin.pos o) (axial M o) r h.positive F.axial_zero h.root ?_
  intro n
  have hl := pair_limit M o r h.pos hr hc hb F.perm F.iso F.axial_translate n
  exact hl.congr fun R => (probe_inner P.e P.v M P.T P.vacuum P.unit P.symm
    P.reflect_form P.empty R n).symm

/-- The endpoint is simultaneously the full norm and the norm off the fixed
space. Its square is a lower bound for the invariant norm above constants. -/
theorem norm_comparison (P : Transfer M H) (C : Completion P)
    (hN : 3 ≤ N) (hβ : 0 < β) (L : Periodic M o hβ) (hd : L.rotor)
    (h3 : N = 3 → ThreeInputs M) (h4 : 4 ≤ N → ChargedGap P) :
    Rate M o P.fullNorm ∧ P.fullNorm < 1 ∧ P.chargeNorm = P.fullNorm ∧
      P.fullNorm ^ 2 ≤ P.invNorm ∧ P.invNorm ≤ P.fullNorm := by
  have hn : 2 ≤ N := by omega
  have F := periodic_facts L
  have hc := periodic_cov L hn hd
  obtain ⟨r,h⟩ := axial_rate F P hβ hc
  have hcharge : r ≤ P.chargeNorm := rate_le_sector F P h P.charged P.charge_inv
    (P.single_charged o hn)
  have hu : r < 1 := by
    by_cases he : N = 3
    · exact three_lt F h (h3 he)
    · exact hcharge.trans_lt (h4 (by omega))
  have hfull : P.fullNorm ≤ r :=
    full_upper P.e P.v M P.T P.vacuum P.unit P.symm P.reflect_form P.empty C.words
      o r h.pos h.le hc (time_bound F P h)
  have he := le_antisymm (hcharge.trans P.charge_le) hfull
  subst r
  exact ⟨h, hu, le_antisymm P.charge_le hcharge, inv_lower P F hc h hu,
    sector_mono _ (inf_le_right : P.invariant ≤ perp P.e)⟩

omit [CompleteSpace H] in
theorem mass_at_endpoint (P : Transfer M H) (h : Rate M o P.fullNorm) :
    spinMass M o = fullMass P :=
  (log_rate (axial M o) P.fullNorm h.pos h.positive h.root).limUnder_eq

/-- Theorem 1.1, fixed-temperature assertion. Both norms are strictly positive,
so the formula for the masses never evaluates the logarithm at zero. -/
theorem theorem_one (P : Transfer M H) (C : Completion P)
    (hN : 3 ≤ N) (hβ : 0 < β) (L : Periodic M o hβ) (hd : L.rotor)
    (h3 : N = 3 → ThreeInputs M) (h4 : 4 ≤ N → ChargedGap P) :
    (∀ h : ℕ, 0 < axial M o h) ∧
    Tendsto (fun h : ℕ => -Real.log (axial M o h) / h) atTop (𝓝 (spinMass M o)) ∧
    0 < P.fullNorm ∧ 0 < P.invNorm ∧
    0 < fullMass P ∧ fullMass P = spinMass M o ∧
    spinMass M o ≤ invMass P ∧ invMass P ≤ 2 * spinMass M o := by
  obtain ⟨h,hu,_,hl,hb⟩ := norm_comparison P C hN hβ L hd h3 h4
  have hpos : 0 < P.invNorm := (pow_pos h.pos 2).trans_le hl
  rw [mass_at_endpoint P h]
  refine ⟨h.positive, log_rate _ _ h.pos h.positive h.root, h.pos, hpos,
    neg_pos.mpr (Real.log_neg h.pos hu), rfl, neg_le_neg (Real.log_le_log hpos hb), ?_⟩
  have hi := Real.log_le_log (pow_pos h.pos 2) hl
  rw [Real.log_pow] at hi
  unfold invMass fullMass
  push_cast at hi
  linarith

/-- Remark 1.2. In four dimensions inversion is itself a rotation. -/
theorem four_components (P : Transfer M H) (C : Completion P)
    (hN : N = 4) (hβ : 0 < β) (L : Periodic M o hβ) (hd : L.rotor)
    (h4 : ChargedGap P) (he : ExactO4 P o) :
    invMass P = 2 * spinMass M o := by
  obtain ⟨h,_,_,hl,_⟩ := norm_comparison P C (by omega) hβ L hd
    (by intro; omega) (fun _ => h4)
  have hu : P.invNorm ≤ P.evenNorm := sector_mono P.T (P.inv_even hN)
  have hi : P.invNorm = P.fullNorm ^ 2 := le_antisymm (hu.trans (he _ h.root)) hl
  rw [mass_at_endpoint P h, invMass, hi, Real.log_pow, fullMass]
  push_cast
  ring

/-- Theorem 1.1, one-loop assertion for all three choices of mass. The family has transfer data at all real parameters.
Only positive inverse temperatures enter the limit and model assumptions. -/
theorem one_loop {Y : ℝ → Type} [∀ b, NormedAddCommGroup (Y b)]
    [∀ b, InnerProductSpace ℂ (Y b)] [∀ b, CompleteSpace (Y b)]
    (m : ℝ → Moments N) (o : Fin N) (P : ∀ b, Transfer (m b) (Y b))
    (hN : 4 ≤ N) (C : ∀ b, 0 < b → Completion (P b))
    (L : ∀ b, ∀ hb : 0 < b, Periodic (m b) o hb)
    (hd : ∀ b hb, (L b hb).rotor)
    (hg : ∀ b, 0 < b → ChargedGap (P b))
    (hl : ChargedLaw N (fun b => (P b).chargeNorm)) :
    OneLoop N (fun b => fullMass (P b)) ∧ OneLoop N (fun b => spinMass (m b) o) ∧
      OneLoop N (fun b => invMass (P b)) := by
  have hc (b : ℝ) (hb : 0 < b) :=
    norm_comparison (P b) (C b hb) (by omega) hb (L b hb) (hd b hb)
      (by intro; omega) (fun _ => hg b hb)
  have H (b : ℝ) (hb : 0 < b) :=
    theorem_one (P b) (C b hb) (by omega) hb (L b hb) (hd b hb)
      (by intro; omega) (fun _ => hg b hb)
  have Hf : OneLoop N (fun b => fullMass (P b)) := by
    unfold ChargedLaw OneLoop at hl
    refine hl.congr' ?_
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with b hb
    simp only [fullMass, (hc b hb).2.2.1]
  have Hs : OneLoop N (fun b => spinMass (m b) o) := by
    unfold OneLoop at Hf
    refine Hf.congr' ?_
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with b hb
    rw [mass_at_endpoint (P b) (hc b hb).1]
  exact ⟨Hf,Hs,squeeze_gap_law (fun b => spinMass (m b) o) (fun b => invMass (P b)) _ Hs
    (fun b hb => by
      rw [mass_at_endpoint (P b) (hc b hb).1]
      exact (H b hb).2.2.2.2.1)
    (fun b hb => (H b hb).2.2.2.2.2.2)⟩

end Spin
