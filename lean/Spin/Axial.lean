-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Spin.Transfer
public import Spin.PlaneFacts
public import Spin.Spectral
public import Spin.Decay
@[expose] public section
noncomputable section
open Filter Topology Finset
namespace Spin

variable {N : ℕ} {M : Moments N} {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  {β : ℝ} {o : Fin N} (F : PlaneFacts M o β) (P : Transfer M H)

theorem Transfer.coord_inner (i : Fin N) (u w : ℤ) (n : ℕ) :
    inner ℂ (P.v (single i u)) ((P.T ^ n) (P.v (single i w))) =
      M [((0,u),i),((n,w),i)] := by
  rw [P.reflect_form]
  simp [reflect, advance, single]

include F in
theorem coord_norm : ‖P.v (single o)‖ ^ 2 = (N : ℝ)⁻¹ := by
  have h := congrArg Complex.re (P.coord_inner o 0 0 0)
  rw [← inner_self_eq_norm_sq (𝕜 := ℂ)]
  change (inner ℂ (P.v (single o)) (P.v (single o))).re = _
  simpa only [pow_zero, one_apply_eq_self,
    Nat.cast_zero, F.square, ← Complex.ofReal_natCast, ← Complex.ofReal_inv, Complex.ofReal_re] using h

structure Rate (M : Moments N) (o : Fin N) (r : ℝ) : Prop where
  pos : 0 < r
  le : r ≤ 1
  positive : ∀ n, 0 < axial M o n
  upper : ∀ n, axial M o n ≤ (N : ℝ)⁻¹ * r ^ n
  root : Tendsto (fun n : ℕ => (axial M o n) ^ ((n : ℝ)⁻¹)) atTop (𝓝 r)

variable [CompleteSpace H]

include P F in
theorem axial_rate (hp : 0 < β) (hc : CovBound M o) : ∃ r, Rate M o r := by
  have eq (n : ℕ) : inner ℂ (P.v (single o)) ((P.T ^ n) (P.v (single o))) =
      (axial M o n : ℂ) := (P.coord_inner o 0 0 n).trans (F.axial_translate 0 n)
  have h1 := eq 1
  rw [pow_one] at h1
  obtain ⟨r, hr, hu, hpos, hb, ht⟩ := spin_rate P.T P.symm P.positive P.contraction
    (P.v (single o)) (by rw [h1, Complex.ofReal_re]; exact F.edge_pos hp hc)
  simp only [eq, Complex.ofReal_re, coord_norm F P] at hpos hb ht
  exact ⟨r, hr, hu, hpos, hb, ht⟩

include F P in
theorem axial_spatial (u : ℤ) (n : ℕ) :
    ‖M [((0,0),o),((n,u),o)]‖ ≤ axial M o n := by
  have h := spatial P.T P.symm P.positive (P.v (single o)) (P.v (single o u)) n
    (by rw [P.coord_inner, P.coord_inner, F.axial_translate, F.axial_translate])
  rw [P.coord_inner, P.coord_inner, F.axial_translate 0 n, Complex.ofReal_re] at h
  have he : ((M [((0,0),o),((n,u),o)]).re : ℂ) = M [((0,0),o),((n,u),o)] :=
    Complex.ext rfl (F.real_pair _ _).symm
  rw [← he, Complex.norm_real, Real.norm_eq_abs]
  exact h

include P F in
theorem time_bound {r : ℝ} (h : Rate M o r) : TimeBound M o r := by
  rintro ⟨p,u⟩ ⟨q,v⟩ n hn
  change p + n = q at hn
  subst q
  have he := F.shift (0,0) (n,v-u) (p,u)
  simp only [Prod.mk_add_mk, zero_add, sub_add_cancel] at he
  rw [add_comm (n : ℤ) p] at he
  rw [he]
  refine (axial_spatial F P _ _).trans ((h.upper n).trans ?_)
  exact mul_le_of_le_one_left (pow_nonneg h.pos.le _) (inv_le_one_of_one_le₀
    (by exact_mod_cast Fin.pos o))

include F in
theorem rate_le_sector {r : ℝ} (h : Rate M o r) (U : Submodule ℂ H)
    (hi : ∀ x ∈ U, P.T x ∈ U) (hv : P.v (single o) ∈ U) :
    r ≤ sectorNorm P.T U := by
  have hb (n : ℕ) : axial M o n ≤ (N : ℝ)⁻¹ * sectorNorm P.T U ^ n := by
    have b := sector_moment P.T U hi _ hv n
    rw [P.coord_inner, F.axial_translate, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos (h.positive n), coord_norm F P] at b
    exact b
  have hq : 0 < sectorNorm P.T U := by
    have b := (h.positive 1).trans_le (hb 1)
    rw [pow_one] at b
    exact pos_of_mul_pos_right b (by positivity)
  exact root_decay_le _ _ _ _ (by have : 0 < N := Fin.pos o; positivity) hq
    (fun i => (h.positive i).le) h.root hb

end Spin
