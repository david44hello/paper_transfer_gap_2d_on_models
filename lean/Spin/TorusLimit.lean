-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Spin.TorusSym
public import Spin.FiniteFacts
public import Spin.EdgeMoment
public import Spin.PlaneFacts
@[expose] public section
noncomputable section
open Filter Topology Finset
namespace Spin

variable {N : ℕ} {o : Fin N} {M : Moments N} {β : ℝ} {hβ : 0 < β}

theorem periodic_facts (P : Periodic M o hβ) : PlaneFacts M o β := by
  let F : ℕ → Moments N := fun n => (P.box n).mom hβ
  have hf (n : ℕ) := finite_facts (torus (P.size n) β hβ) (P.box n).spins (P.box n).μ
      (wrap (P.size n)) o (P.box n).signed
  have eq (A B : Word N) (h : ∀ n, F n A = F n B) : M A = M B :=
    tendsto_nhds_unique ((P.limit A).congr' (Eventually.of_forall h)) (P.limit B)
  have const (A : Word N) (c : ℂ) (h : ∀ n, F n A = c) : M A = c :=
    tendsto_nhds_unique ((P.limit A).congr' (Eventually.of_forall h)) tendsto_const_nhds
  constructor
  · exact fun A B h => eq A B fun n => (hf n).1 A B h
  · exact fun p => const _ _ fun n => (hf n).2.1 p
  · intro p q i j
    by_cases hij : i = j
    · subst j
      rw [ite_eq_left rfl]
      exact eq _ _ fun n => by simpa only [F, Box.mom, ite_true] using (hf n).2.2.1 p q i i
    · rw [ite_eq_right hij]
      exact const _ _ fun n => by simpa only [F, Box.mom, ite_eq_right hij] using (hf n).2.2.1 p q i j
  · exact fun p => const _ _ fun n => (hf n).2.2.2.1 p
  · intro p q
    have h : Tendsto (fun n => (F n [(p,o),(q,o)]).im) atTop (𝓝 (M [(p,o),(q,o)]).im) :=
      (Complex.continuous_im.tendsto _).comp (P.limit _)
    exact tendsto_nhds_unique (h.congr' (Eventually.of_forall
      (fun n => (hf n).2.2.2.2 p q))) tendsto_const_nhds
  · exact fun p q u => eq _ _ fun n => box_shift (P.box n) hβ p q u
  · exact fun p q => eq _ _ fun n => box_swap (P.box n) hβ p q
  · let p : Slot N := ((0,0),o)
    let q : Slot N := ((1,0),o)
    have hf' (n : ℕ) : 0 ≤ (F n [p,p,q,q]).re ∧
        (β / Real.exp β) * (F n [p,p,q,q]).re ≤ (F n [p,q]).re := by
      exact edge_four (torus (P.size n) β hβ) (P.box n).spins (P.box n).μ
        (wrap (P.size n)) o (P.box n).localSigns ((0,0),true) β hβ
        (by simp [torus, wrap]) (by simp [torus, wrap]) rfl
    have h (w : Word N) : Tendsto (fun n => (F n w).re) atTop (𝓝 (M w).re) :=
      (Complex.continuous_re.tendsto _).comp (P.limit _)
    exact ⟨ge_of_tendsto (h _) (Eventually.of_forall fun n => (hf' n).1),
      le_of_tendsto_of_tendsto ((h _).const_mul _) (h _) (Eventually.of_forall fun n => (hf' n).2)⟩

end Spin
