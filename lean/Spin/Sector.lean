-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Spin.Definitions
public import Spin.Imports
@[expose] public section
noncomputable section
open Filter Topology Finset
namespace Spin

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E]

private lemma sector_apply_le (T : E →L[ℂ] E) (U : Submodule ℂ E) (x : E) (hx : x ∈ U) :
    ‖T x‖ ≤ sectorNorm T U * ‖x‖ :=
  (T.comp U.subtypeL).le_opNorm ⟨x, hx⟩

theorem sector_mono [CompleteSpace E] (T : E →L[ℂ] E) {U W : Submodule ℂ E} (h : U ≤ W) :
    sectorNorm T U ≤ sectorNorm T W := by
  exact (T.comp U.subtypeL).opNorm_le_bound (norm_nonneg (T.comp W.subtypeL)) fun x =>
    sector_apply_le T W x (h x.property)

theorem sector_moment [CompleteSpace E] (T : E →L[ℂ] E) (U : Submodule ℂ E) (h : ∀ x ∈ U, T x ∈ U)
    (v : E) (hv : v ∈ U) (n : ℕ) : ‖inner ℂ v ((T ^ n) v)‖ ≤ ‖v‖ ^ 2 * (sectorNorm T U) ^ n := by
  have hT : Set.MapsTo T (U : Set E) U := fun x hx => h x hx
  have hpow : ‖(T ^ n) v‖ ≤ sectorNorm T U ^ n * ‖v‖ := by
    induction n with
    | zero => simp
    | succ n ih =>
      have hx : (T ^ n) v ∈ U := by
        rw [pow_apply_eq_iterate]
        exact hT.iterate n hv
      rw [pow_succ', pow_succ', mul_assoc]
      exact (sector_apply_le T U _ hx).trans
        (mul_le_mul_of_nonneg_left ih (norm_nonneg (T.comp U.subtypeL)))
  calc
    _ ≤ ‖v‖ * ‖(T ^ n) v‖ := norm_inner_le_norm _ _
    _ ≤ ‖v‖ * (sectorNorm T U ^ n * ‖v‖) := mul_le_mul_of_nonneg_left hpow (norm_nonneg _)
    _ = _ := by ring

theorem sector_dense [CompleteSpace E] (T : E →L[ℂ] E) (U : Submodule ℂ E) (S : Set E)
    (hd : (U : Set E) ⊆ closure S) (r : ℝ) (hr : 0 ≤ r)
    (hb : ∀ x ∈ S, ‖T x‖ ≤ r * ‖x‖) : sectorNorm T U ≤ r := by
  apply (T.comp U.subtypeL).opNorm_le_bound hr
  intro x
  exact le_on_closure (f := fun y => ‖T y‖) (g := fun y => r * ‖y‖) hb
    T.continuous.norm.continuousOn (continuous_const.mul continuous_id.norm).continuousOn
    (hd x.property)

theorem span_moment [CompleteSpace E] (T : E →L[ℂ] E) (S : Set E) (r : ℝ) (hr : 0 ≤ r)
    (hp : ∀ x ∈ S, ∀ y ∈ S, ∃ C : ℝ, 0 ≤ C ∧ ∀ n : ℕ, ‖inner ℂ x ((T ^ n) y)‖ ≤ C * r ^ n)
    (v : E) (hv : v ∈ Submodule.span ℂ S) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ n : ℕ, ‖inner ℂ v ((T ^ n) v)‖ ≤ C * r ^ n := by
  refine Submodule.span_induction₂
    (p := fun x y _ _ => ∃ C : ℝ, 0 ≤ C ∧ ∀ n : ℕ, ‖inner ℂ x ((T ^ n) y)‖ ≤ C * r ^ n)
    (fun x y hx hy => hp x hx y hy) ?_ ?_ ?_ ?_ ?_ ?_ hv hv
  · exact fun _ _ => ⟨1, zero_le_one, fun n => by simpa using pow_nonneg hr n⟩
  · exact fun _ _ => ⟨1, zero_le_one, fun n => by simpa using pow_nonneg hr n⟩
  · rintro x y z _ _ _ ⟨C, hC, hx⟩ ⟨D, hD, hy⟩
    refine ⟨C + D, add_nonneg hC hD, fun n => ?_⟩
    rw [inner_add_left, add_mul]
    exact (norm_add_le _ _).trans (add_le_add (hx n) (hy n))
  · rintro x y z _ _ _ ⟨C, hC, hy⟩ ⟨D, hD, hz⟩
    refine ⟨C + D, add_nonneg hC hD, fun n => ?_⟩
    rw [map_add, inner_add_right, add_mul]
    exact (norm_add_le _ _).trans (add_le_add (hy n) (hz n))
  · rintro a x y _ _ ⟨C, hC, hxy⟩
    refine ⟨‖a‖ * C, mul_nonneg (norm_nonneg _) hC, fun n => ?_⟩
    rw [inner_smul_left, norm_mul, RCLike.norm_conj, mul_assoc]
    exact mul_le_mul_of_nonneg_left (hxy n) (norm_nonneg _)
  · rintro a x y _ _ ⟨C, hC, hxy⟩
    refine ⟨‖a‖ * C, mul_nonneg (norm_nonneg _) hC, fun n => ?_⟩
    rw [map_smul, inner_smul_right, norm_mul, mul_assoc]
    exact mul_le_mul_of_nonneg_left (hxy n) (norm_nonneg _)

end Spin
