-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Spin.RotationWords
public import Spin.RotateFinite
public import Spin.UnitaryExtension
@[expose] public section
noncomputable section
open Filter Topology Finset
namespace Spin

open Bond MeasureTheory
variable {N : ℕ} [NeZero N]

private def rotatedGram (g : SpinMatrix N) (w z : Future N) (m : Moments N) : ℂ :=
  rotateWord g w (fun a => rotateWord g z (fun b => m (reflect a ++ advance 0 b)))

private theorem rotated_finite {β : ℝ} (hβ : 0 < β) (g : SpinMatrix N) (hg : Orthogonal g)
    (w z : Future N) (k : ℕ) :
    let m := finiteMom (torus k β hβ) (sphereSites N (Vertex k))
        (productLaw (Vertex k) (sphereLaw N)) (wrap k)
    rotatedGram g w z m = m (reflect w ++ advance 0 z) := by
  let s := sphereSites N (Vertex k)
  let L := expect (productLaw (Vertex k) (sphereLaw N)) ((torus k β hβ).weight s)
  obtain ⟨F,hF,hL⟩ := ortho_change (torus k β hβ) g hg
  let l : ℕ × ℤ → Site := fun a => (-(a.1 : ℤ),a.2)
  let r : ℕ × ℤ → Site := fun a => ((a.1 : ℤ) + (0 : ℕ),a.2)
  intro m
  have h (a b : Future N) :
      m (reflect a ++ advance 0 b) = L (readWord k l a * readWord k r b) := by
    simp only [m, finiteMom, List.map_append, List.prod_append]
    rfl
  have hz (a : Future N) :
      rotateWord g z (fun b => m (reflect a ++ advance 0 b)) =
        L (readWord k l a * (readWord k r z).comp F) := by
    simp_rw [h]
    exact rotate_eval g F hF r z (L.comp (LinearMap.mulLeft ℂ (readWord k l a)))
  unfold rotatedGram
  simp_rw [hz]
  have hw := rotate_eval g F hF l w (L.comp (LinearMap.mulRight ℂ ((readWord k r z).comp F)))
  refine hw.trans ?_
  rw [h]
  exact hL (readWord k l w * readWord k r z)

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] {M : Moments N}

theorem rotation_gram {β : ℝ} (hβ : 0 < β) (L : SquareLimit M hβ) (S : WordSpace M H)
    (g : SpinMatrix N) (hg : Orthogonal g) (w z : Future N) :
    inner ℂ (rotateWord g w S.v) (rotateWord g z S.v) = inner ℂ (S.v w) (S.v z) := by
  obtain ⟨k,_,hl⟩ := L
  let F (n : ℕ) := finiteMom (torus (k n) β hβ) (sphereSites N (Vertex (k n)))
        (productLaw (Vertex (k n)) (sphereLaw N)) (wrap (k n))
  have ht : Tendsto (fun n => rotatedGram g w z (F n)) atTop (𝓝 (rotatedGram g w z M)) := by
    refine rotate_limit g w (fun n a => rotateWord g z
      (fun b => F n (reflect a ++ advance 0 b))) _ ?_
    intro a
    exact rotate_limit g z (fun n b => F n (reflect a ++ advance 0 b)) _
      (fun b => hl (reflect a ++ advance 0 b))
  rw [rotate_inner_left]
  simp_rw [rotate_inner_right, S.gram]
  exact tendsto_nhds_unique (ht.congr (fun n => rotated_finite hβ g hg w z (k n)))
    (hl (reflect w ++ advance 0 z))

theorem rotation_exists [CompleteSpace H] {β : ℝ} (hβ : 0 < β)
    (L : SquareLimit M hβ) (S : WordSpace M H) :
    ∃ U : SpinMatrix N → H ≃ₗᵢ[ℂ] H, ∀ g, Orthogonal g →
      ∀ w, U g (S.v w) = rotateWord g w S.v := by
  classical
  have ha (g : SpinMatrix N) : ∃ U : H ≃ₗᵢ[ℂ] H,
      Orthogonal g → ∀ w, U (S.v w) = rotateWord g w S.v := by
    by_cases hg : Orthogonal g
    · obtain ⟨U,hU⟩ := unitary_extension S.v (fun w => rotateWord g w S.v) S.dense
        (rotated_dense g hg _ S.dense) (rotation_gram hβ L S g hg)
      exact ⟨U, fun _ => hU⟩
    · exact ⟨LinearIsometryEquiv.refl ℂ H, fun h => (hg h).elim⟩
  exact Classical.axiomOfChoice ha

end Spin
