-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Spin.BondIntegral
public import Spin.BondLimit
public import Spin.BondExpansion
@[expose] public section
noncomputable section
open Filter Topology Finset
namespace Spin

open MeasureTheory
open scoped ComplexConjugate
namespace Bond
variable {k N : ℕ}

def halfWord (k : ℕ) (w : Future N) : C(Half k N,ℂ) :=
  (w.map fun a => (sphereSites N (Side k)).comp
    (⟨a.1.1 % (k+2), Nat.mod_lt _ (by omega)⟩, (a.1.2 : Row k)) a.2).prod

theorem half_eval (w : Future N) (z : Half k N × Half k N)
    (hw : ∀ a ∈ w, a.1.1 < k+2) :
    evalWord k (reflect w) (stitch k N z) = halfWord k w z.1 ∧
    evalWord k (advance 1 w) (stitch k N z) = halfWord k w z.2 := by
  induction w with
  | nil => simp [reflect,advance,evalWord,halfWord]
  | cons a w ih =>
    obtain ⟨ha,hw⟩ := List.forall_mem_cons.mp hw
    obtain ⟨hl,hr⟩ := ih hw
    rcases a with ⟨⟨t,u⟩,i⟩
    change t < k+2 at ha
    let p : Side k := (⟨t, ha⟩, (u : Row k))
    have hp : wrap k (-(t : ℤ),u) = leftSite p := by simp [p, wrap, leftSite]
    have hq : wrap k ((t : ℤ) + (1 : ℕ),u) = rightSite p := by simp [p, wrap, rightSite]
    have hmod : (⟨t % (k+2), Nat.mod_lt t (by omega)⟩ : Fin (k+2)) = ⟨t,ha⟩ :=
      Fin.ext (Nat.mod_eq_of_lt ha)
    simp only [evalWord, halfWord] at hl hr ⊢
    simp only [reflect,advance,List.map_cons,List.prod_cons,mul_apply] at hl hr ⊢
    rw [hl, hr, hp, hq, hmod]
    simp only [Spins.comp_apply, sphereSites, productSpins, ContinuousMap.coe_mk,
      stitch_left, stitch_right]
    exact ⟨rfl,rfl⟩

variable [NeZero N]

/-- Bond-reflection positivity follows from independent halves of the torus
and the positive kernel carried by its two cuts. -/
theorem bond_positive {M : Moments N} {β : ℝ} (hβ : 0 < β) (L : SquareLimit M hβ) :
    ReflectionPositive M 1 := by
  apply bond_limit hβ L
  intro I _ w c k hw
  apply wave_nonneg hβ w c
  apply positive_integral hβ _ _ (∑ i, c i • halfWord k (w i))
  · intro z
    simp only [wave, sum_apply, smul_apply]
    exact sum_congr rfl fun i _ => congrArg (c i • ·) (half_eval (w i) z (hw i)).1
  · intro z
    simp only [wave, sum_apply, smul_apply]
    exact sum_congr rfl fun i _ => congrArg (c i • ·) (half_eval (w i) z (hw i)).2

end Bond
end Spin
