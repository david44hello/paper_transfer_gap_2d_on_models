-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Spin.Rows
public import Spin.SphereModel
@[expose] public section
noncomputable section
open Filter Topology Finset
namespace Spin

open MeasureTheory
namespace Bond
variable {k N : ℕ}
abbrev Half (k N : ℕ) := Side k → UnitSpin N
abbrev Row (k : ℕ) := ZMod (2*k+4)
abbrev Boundary (k N : ℕ) := Bool × Row k × Fin N

def stitch (k N : ℕ) : Half k N × Half k N ≃ᵐ (Vertex k → UnitSpin N) :=
  (MeasurableEquiv.sumPiEquivProdPi (fun _ : Side k ⊕ Side k => UnitSpin N)).symm.trans
    (MeasurableEquiv.piCongrLeft (fun _ : Vertex k => UnitSpin N) (halves k))

theorem stitch_law [NeZero N] :
    MeasurePreserving (stitch k N)
      ((productLaw (Side k) (sphereLaw N)).prod (productLaw (Side k) (sphereLaw N)))
      (productLaw (Vertex k) (sphereLaw N)) :=
  (measurePreserving_piCongrLeft (fun _ : Vertex k => sphereLaw N) (halves k)).comp
    (measurePreserving_sumPiEquivProdPi_symm (fun _ : Side k ⊕ Side k => sphereLaw N))

@[simp] theorem stitch_left (z : Half k N × Half k N) (p : Side k) :
    stitch k N z (leftSite p) = z.1 p := by
  change stitch k N z (halves k (Sum.inl p)) = _
  simp [stitch, MeasurableEquiv.coe_piCongrLeft]
  rfl

@[simp] theorem stitch_right (z : Half k N × Half k N) (p : Side k) :
    stitch k N z (rightSite p) = z.2 p := by
  change stitch k N z (halves k (Sum.inr p)) = _
  simp [stitch, MeasurableEquiv.coe_piCongrLeft]
  rfl

def edge (β : ℝ) (x y : UnitSpin N) : ℝ :=
  ∑ i, β * sphereCoord N i x * sphereCoord N i y

private lemma edge_symm (β : ℝ) (x y : UnitSpin N) : edge β x y = edge β y x :=
  sum_congr rfl fun _ _ => mul_right_comm _ _ _

def energy (β : ℝ) (x : Half k N) : ℝ :=
  (∑ t : Fin (k+2), ∑ u : Row k, edge β (x (t,u)) (x (t,u+1))) +
  (∑ t : Fin (k+1), ∑ u : Row k, edge β (x (t.castSucc,u)) (x (t.succ,u)))

theorem energy_cont (β : ℝ) : Continuous (energy (k := k) (N := N) β) := by
  unfold energy edge
  fun_prop

def boundary (e : Boundary k N) : C(Half k N,ℝ) :=
  (sphereCoord N e.2.2).comp
    ⟨fun x => x ((if e.1 then 0 else Fin.last (k+1)), e.2.1), continuous_apply _⟩

def cross (β : ℝ) (x y : Half k N) : ℝ :=
  ∑ i : Boundary k N, β * boundary i x * boundary i y

private theorem split_at (A : Vertex k → ℝ) :
    ∑ p, A p = (∑ t, ∑ u, A (leftSite (k := k) (t,u))) +
      ∑ t, ∑ u, A (rightSite (k := k) (t,u)) := by
  rw [← Equiv.sum_comp (halves k) A, Fintype.sum_sum_type, Fintype.sum_prod_type,
      Fintype.sum_prod_type]
  rfl

theorem energy_split {β : ℝ} (hβ : 0 < β) (z : Half k N × Half k N) :
    (∑ e, (torus k β hβ).bond (sphereSites N (Vertex k)) e (stitch k N z)) =
      energy β z.1 + energy β z.2 + cross β z.1 z.2 := by
  let s := stitch k N z
  have hw (e : Vertex k × Bool) :
      (torus k β hβ).bond (sphereSites N (Vertex k)) e s =
        edge β (s e.1) (s (e.1 + if e.2 then (1,0) else (0,1))) := by
    simp only [Graph.bond, torus, Spins.dot, smul_apply, smul_eq_mul,
      sum_apply, mul_apply, sphereSites, productSpins, edge, Finset.mul_sum, mul_assoc,
      ContinuousMap.coe_mk]
  change ∑ e, (torus k β hβ).bond (sphereSites N (Vertex k)) e s = _
  simp_rw [hw]
  rw [Fintype.sum_prod_type]
  simp only [Fintype.sum_bool, ite_true, Bool.false_eq_true, ite_false, sum_add_distrib]
  rw [split_at, split_at]
  have hl (t : Fin (k+2)) (u : Row k) :
      leftSite (k := k) (t,u) + (0,1) = leftSite (k := k) (t,u+1) := by
    simp [leftSite]
  have hr (t : Fin (k+2)) (u : Row k) :
      rightSite (k := k) (t,u) + (0,1) = rightSite (k := k) (t,u+1) := by
    simp [rightSite]
  rw [Fin.sum_univ_succ, Fin.sum_univ_castSucc (fun (t : Fin (k+2)) =>
    ∑ u : Row k, edge β (s (rightSite (t,u))) (s (rightSite (t,u) + (1,0))))]
  simp only [hl, hr, left_next, right_next, cross_zero, cross_last, s, stitch_left, stitch_right]
  unfold energy cross
  rw [Fintype.sum_prod_type, Fintype.sum_bool]
  simp only [Fintype.sum_prod_type, boundary, ContinuousMap.comp_apply, ContinuousMap.coe_mk,
    ite_true, Bool.false_eq_true, ite_false]
  simp_rw [show ∀ t : Fin (k+1), ∀ u : Row k,
     edge β (z.1 (t.succ,u)) (z.1 (t.castSucc,u)) =
       edge β (z.1 (t.castSucc,u)) (z.1 (t.succ,u)) from fun _ _ => edge_symm _ _ _,
    show ∀ u : Row k, edge β (z.2 (Fin.last (k+1),u)) (z.1 (Fin.last (k+1),u)) =
      edge β (z.1 (Fin.last (k+1),u)) (z.2 (Fin.last (k+1),u)) from fun _ => edge_symm _ _ _]
  unfold edge
  ring

end Bond
end Spin
