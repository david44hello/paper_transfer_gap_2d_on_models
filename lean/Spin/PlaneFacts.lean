-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Spin.Plane
@[expose] public section
noncomputable section
open Filter Topology Finset
namespace Spin

/-- Identities of the zero-field periodic plane state, and the comparison
of the second and fourth edge moments. -/
structure PlaneFacts {N : ℕ} (M : Moments N) (o : Fin N) (β : ℝ) : Prop where
  perm : ∀ A B : Word N, A.Perm B → M A = M B
  zero : ∀ p : Site, M [(p,o)] = 0
  iso : ∀ (p q : Site) (i j : Fin N), M [(p,i),(q,j)] = if i = j then M [(p,o),(q,o)] else 0
  square : ∀ p : Site, M [(p,o),(p,o)] = ((N : ℂ)⁻¹)
  real_pair : ∀ p q : Site, (M [(p,o),(q,o)]).im = 0
  shift : ∀ p q u : Site, M [(p+u,o),(q+u,o)] = M [(p,o),(q,o)]
  swap : ∀ p q : Site, M [(p.swap,o),(q.swap,o)] = M [(p,o),(q,o)]
  edge : let p : Slot N := ((0,0),o)
         let q : Slot N := ((1,0),o)
         0 ≤ (M [p,p,q,q]).re ∧ (β / Real.exp β) * (M [p,p,q,q]).re ≤ (M [p,q]).re

variable {N : ℕ} {M : Moments N} {o : Fin N} {β : ℝ} (F : PlaneFacts M o β)

include F

theorem PlaneFacts.axial_zero : axial M o 0 = (N : ℝ)⁻¹ := by
  unfold axial
  rw [Nat.cast_zero, F.square]
  simp

theorem PlaneFacts.axial_translate (u : ℤ) (h : ℕ) :
    M [((0,u),o),((h,u),o)] = (axial M o h : ℂ) := by
  have he := F.shift (0,0) (h,0) (0,u)
  simp only [Prod.mk_add_mk, add_zero, zero_add] at he
  rw [he]
  exact Complex.ext rfl (F.real_pair _ _)

theorem PlaneFacts.spatial_bound {r : ℝ} (h : TimeBound M o r) : SpaceBound M o r := by
  intro p q n hn
  rw [← F.swap]
  exact h _ _ n hn

/-- If the axial first moment were zero, the covariance estimate would force the
mixed fourth moment to be the product of the one-site second moments. The edge
inequality then rules out zero. This avoids a support assumption on the limit. -/
theorem PlaneFacts.edge_pos (hp : 0 < β) (hc : CovBound M o) : 0 < axial M o 1 := by
  let p : Slot N := ((0,0),o)
  let q : Slot N := ((1,0),o)
  have hn : 0 < (N : ℝ) := by exact_mod_cast (Nat.pos_of_ne_zero (Fin.pos o).ne')
  have hcst : 0 < β / Real.exp β := div_pos hp (Real.exp_pos _)
  obtain ⟨hnn,hb⟩ := F.edge
  change (β / Real.exp β) * (M [p,p,q,q]).re ≤ (M [p,q]).re at hb
  unfold axial
  rw [Nat.cast_one]
  change 0 < (M [p,q]).re
  by_contra! hz
  have h0 : (M [p,q]).re = 0 := le_antisymm hz ((mul_nonneg hcst.le hnn).trans hb)
  have he : M [p,q] = 0 := Complex.ext h0 (F.real_pair _ _)
  have hh := hc [p,p] [q,q] 0 le_rfl (by simp [p, q] at he ⊢; exact he)
  have heq : M [p,p,q,q] = M [p,p] * M [q,q] := by
    simpa only [List.cons_append, List.nil_append, mul_zero, norm_le_zero_iff, sub_eq_zero] using hh
  rw [heq, F.square, F.square, h0] at hb
  have hpos : 0 < (((N : ℂ)⁻¹) * (N : ℂ)⁻¹).re := by
    rw [← Complex.ofReal_natCast, ← Complex.ofReal_inv, ← Complex.ofReal_mul, Complex.ofReal_re]
    positivity
  exact (mul_pos hcst hpos).not_ge hb

end Spin
