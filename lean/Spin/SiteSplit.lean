-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Spin.BondSplit
@[expose] public section
noncomputable section
open Filter Topology Finset
namespace Spin

namespace SiteCut
variable {k N : ℕ}
abbrev Edge (k : ℕ) := Vertex k × Bool
def negSide (k : ℕ) := univ.filter fun p : Vertex k => k+2 < p.1.val
def posSide (k : ℕ) := univ.filter fun p : Vertex k => 0 < p.1.val ∧ p.1.val < k+2

def flip (k : ℕ) : Equiv.Perm (Vertex k) :=
  ⟨fun p => (-p.1,p.2),fun p => (-p.1,p.2),by intro p; simp,by intro p; simp⟩

@[simp] theorem flip_flip (p : Vertex k) : flip k (flip k p) = p := by simp [flip]

theorem disjoint (k : ℕ) : Disjoint (negSide k) (posSide k) := by
  simp only [disjoint_left, negSide, posSide, mem_filter, mem_univ, true_and]
  intros
  omega

theorem flip_mem (p : Vertex k) : flip k p ∈ negSide k ↔ p ∈ posSide k := by
  simp only [negSide, posSide, mem_filter, mem_univ, true_and, flip, Equiv.coe_fn_mk]
  by_cases h : p.1 = 0
  · simp [h]
  have : NeZero p.1 := ⟨h⟩
  rw [ZMod.val_neg_of_ne_zero]
  have := (ZMod.val_eq_zero p.1).not.mpr h
  omega

theorem flip_mem' (p : Vertex k) : flip k p ∈ posSide k ↔ p ∈ negSide k := by
  rw [← flip_mem, flip_flip]

theorem flip_fixed (p : Vertex k) (ha : p ∉ negSide k) (hb : p ∉ posSide k) :
    flip k p = p := by
  refine Prod.ext ?_ rfl
  change -p.1 = p.1
  by_cases h : p.1 = 0
  · simp [h]
  have : NeZero p.1 := ⟨h⟩
  apply ZMod.val_injective
  rw [ZMod.val_neg_of_ne_zero]
  simp only [negSide, posSide, mem_filter, mem_univ, true_and] at ha hb
  have := (ZMod.val_eq_zero p.1).not.mpr h
  omega

def dst (e : Edge k) := e.1 + if e.2 then (1,0) else (0,1)

theorem no_cross (e : Edge k) : ¬ ((e.1 ∈ negSide k ∨ dst e ∈ negSide k) ∧
    (e.1 ∈ posSide k ∨ dst e ∈ posSide k)) := by
  rcases e with ⟨⟨t,u⟩,b⟩
  cases b
  · simp [negSide, posSide, dst]
    omega
  · have hone : (1 : ZMod (2*k+4)).val = 1 := by
      simpa using ZMod.val_natCast_of_lt (show 1 < 2*k+4 by omega)
    have hlt := ZMod.val_lt t
    simp only [negSide, posSide, mem_filter, mem_univ, true_and, dst, ite_true,
      Prod.fst_add, ZMod.val_add, hone]
    by_cases hm : t.val + 1 < 2*k+4
    · rw [Nat.mod_eq_of_lt hm]
      omega
    · rw [show t.val + 1 = 2*k+4 by omega, Nat.mod_self]
      omega

def reflectEdge (e : Edge k) : Edge k :=
  (if e.2 then flip k (dst e) else flip k e.1,e.2)

theorem reflect_invol : Function.Involutive (reflectEdge (k := k)) := by
  rintro ⟨⟨t,u⟩,b⟩
  cases b <;> simp [reflectEdge, dst, flip]

def swapEdges (k : ℕ) : Equiv.Perm (Edge k) :=
  ⟨reflectEdge, reflectEdge, reflect_invol, reflect_invol⟩

def coef (e : Edge k) : ℝ :=
  if e.1 ∈ posSide k ∨ dst e ∈ posSide k then 0
  else if e.1 ∈ negSide k ∨ dst e ∈ negSide k then 1 else 1/2

theorem reflected_endpoints (e : Edge k) :
    ((reflectEdge e).1 = flip k (dst e) ∧ dst (reflectEdge e) = flip k e.1) ∨
    ((reflectEdge e).1 = flip k e.1 ∧ dst (reflectEdge e) = flip k (dst e)) := by
  rcases e with ⟨⟨t,u⟩,b⟩
  cases b <;> simp [reflectEdge, dst, flip]

theorem coef_sum (e : Edge k) : coef e + coef (reflectEdge e) = 1 := by
  have h := no_cross e
  unfold coef
  rcases reflected_endpoints e with ⟨ha,hb⟩ | ⟨ha,hb⟩ <;>
    rw [ha,hb] <;> simp only [flip_mem, flip_mem'] <;>
    split_ifs <;> first | norm_num; done | tauto

def term (β : ℝ) (x : Vertex k → UnitSpin N) (e : Edge k) :=
  Bond.edge β (x e.1) (x (dst e))

theorem term_flip (β : ℝ) (x : Vertex k → UnitSpin N) (e : Edge k) :
    term β (x ∘ flip k) (reflectEdge e) = term β x e := by
  unfold term
  rcases reflected_endpoints e with ⟨ha,hb⟩ | ⟨ha,hb⟩ <;>
    simp only [Function.comp_apply,ha,hb,flip_flip]
  exact sum_congr rfl fun _ _ => mul_right_comm _ _ _

def partialEnergy (β : ℝ) : C(Vertex k → UnitSpin N,ℝ) :=
  ⟨fun x => ∑ e, coef e * term β x e, by unfold term Bond.edge; fun_prop⟩

theorem energy_sum (β : ℝ) (x : Vertex k → UnitSpin N) :
    partialEnergy β x + partialEnergy β (x ∘ flip k) = ∑ e, term β x e := by
  change (∑ e, coef e * term β x e) + (∑ e, coef e * term β (x ∘ flip k) e) = _
  rw [← Equiv.sum_comp (swapEdges k) (fun e => coef e * term β (x ∘ flip k) e), ← sum_add_distrib]
  apply sum_congr rfl
  intro e _
  change _ + coef (reflectEdge e) * term β (x ∘ flip k) (reflectEdge e) = _
  rw [term_flip, ← add_mul, coef_sum, one_mul]

theorem partial_dep (β : ℝ) (x y : Vertex k → UnitSpin N)
    (he : ∀ i, i ∉ posSide k → x i = y i) : partialEnergy β x = partialEnergy β y := by
  apply sum_congr rfl
  intro e _
  by_cases h : e.1 ∈ posSide k ∨ dst e ∈ posSide k
  · simp [coef,h]
  · rw [term,term,he e.1 (not_or.mp h).1, he (dst e) (not_or.mp h).2]

theorem weight_split {β : ℝ} (hβ : 0 < β) (x : Vertex k → UnitSpin N) :
    (torus k β hβ).weight (sphereSites N (Vertex k)) x =
      Real.exp (partialEnergy β x) * Real.exp (partialEnergy β (x ∘ flip k)) := by
  rw [← Real.exp_add, energy_sum]
  change Real.exp _ = _
  congr 1
  refine sum_congr rfl fun e _ => ?_
  simp only [Graph.bond, torus, Spins.dot, smul_apply, smul_eq_mul,
    sum_apply, mul_apply, sphereSites, productSpins, term, dst, Bond.edge, Finset.mul_sum, mul_assoc,
    ContinuousMap.coe_mk]

end SiteCut
end Spin
