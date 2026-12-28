-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Spin.Definitions
public import Spin.Imports
@[expose] public section
noncomputable section
open Filter Topology Finset
namespace Spin

open scoped InnerProductSpace ComplexConjugate

variable {A E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E]

def center (e x : E) := x - inner ℂ e x • e

theorem center_mem [CompleteSpace E] (e : E) (he : inner ℂ e e = 1) (x : E) :
    center e x ∈ perp e := by
  rw [perp, Submodule.mem_orthogonal_singleton_iff_inner_right, center, inner_sub_right,
    inner_smul_right, he, mul_one, sub_self]

/-- Centering is continuous and linear, and fixes every vector orthogonal to `e`. -/
theorem dense_center [CompleteSpace E] (e : E) (v : A → E)
    (h : Dense ((Submodule.span ℂ (Set.range v)) : Set E)) :
    (perp e : Set E) ⊆
      closure ((Submodule.span ℂ (Set.range (fun a => center e (v a)))) : Set E) := by
  let C : E →L[ℂ] E := ContinuousLinearMap.id ℂ E - InnerProductSpace.rankOne ℂ e e
  intro x hx
  have horth : inner ℂ e x = 0 := Submodule.mem_orthogonal_singleton_iff_inner_right.mp hx
  have hfix : C x = x := by
    change center e x = x
    simp [center, horth]
  have himage := Submodule.image_span_subset_span C.toLinearMap (Set.range v)
  rw [← Set.range_comp] at himage
  exact closure_mono himage (image_closure_subset_closure_image C.continuous ⟨x, h x, hfix⟩)

theorem perp_inv [CompleteSpace E] (T : E →L[ℂ] E) (e : E) (he : T e = e)
    (hs : ∀ x y, inner ℂ (T x) y = inner ℂ x (T y)) :
    ∀ x ∈ perp e, T x ∈ perp e := by
  intro x hx
  rw [perp, Submodule.mem_orthogonal_singleton_iff_inner_right, ← hs, he]
  exact Submodule.mem_orthogonal_singleton_iff_inner_right.mp hx

/-- The transfer inner product of centered classes is the corresponding covariance. -/
theorem center_inner [CompleteSpace E] (T : E →L[ℂ] E) (e : E) (he : T e = e)
    (hn : inner ℂ e e = 1)
    (hs : ∀ x y, inner ℂ (T x) y = inner ℂ x (T y)) (x y : E) (n : ℕ) :
    inner ℂ (center e x) ((T ^ n) (center e y)) =
      inner ℂ x ((T ^ n) y) - inner ℂ x e * inner ℂ e y := by
  have hinv : Set.MapsTo T (perp e) (perp e) := fun z hz => perp_inv T e he hs z hz
  have horth : inner ℂ e ((T ^ n) (center e y)) = 0 := by
    rw [pow_apply_eq_iterate]
    exact Submodule.mem_orthogonal_singleton_iff_inner_right.mp
      (hinv.iterate n (center_mem e hn y))
  have hfix : (T ^ n) e = e := by
    rw [pow_apply_eq_iterate, Function.iterate_fixed he]
  rw [center, inner_sub_left, inner_smul_left, horth, mul_zero, sub_zero,
    center, map_sub, map_smul, hfix, inner_sub_right, inner_smul_right,
    mul_comm (inner ℂ e y)]

end Spin
