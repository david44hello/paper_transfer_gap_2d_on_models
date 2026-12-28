-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Spin.Imports
public import Spin.Realization
public import Spin.SphereModel
public import Spin.Reference
public import Spin.TorusSym
@[expose] public section
noncomputable section
open Filter Topology Finset
namespace Spin

open MeasureTheory

variable {N : ℕ}

private def translateSlot (u : Site) (p : Slot N) : Slot N := (p.1 + u, p.2)

-- The same change of variables works for every coordinate of every letter,
-- including repeated sites and repeated coordinates.
private theorem box_word_shift {k : ℕ} {o : Fin N} {β : ℝ} (B : Box N k o)
    (hβ : 0 < β) (u : Site) (A : Word N) :
    B.mom hβ (A.map (translateSlot u)) = B.mom hβ A := by
  let σ := Equiv.addRight (wrap k u)
  obtain ⟨F, hF, hinv⟩ := B.permute σ
  have hwrap (p : Site) : wrap k (p + u) = σ (wrap k p) := by
    change wrap k (p + u) = wrap k p + wrap k u
    apply Prod.ext <;> simp [wrap]
  let w := (torus k β hβ).weight B.spins
  have hw : ∀ x, w (F x) = w x :=
    torus_weight_permute B hβ σ (Equiv.refl Bool)
      (fun v b => add_right_comm v (if b then (1,0) else (0,1)) (wrap k u)) F hF
  let f (D : Word N) := (D.map fun p => B.spins.comp (wrap k p.1) p.2).prod
  have hf (x : B.X) : f A (F x) = f (A.map (translateSlot u)) x := by
    induction A with
    | nil => rfl
    | cons a A ih =>
      change B.spins.comp (wrap k a.1) a.2 (F x) * f A (F x) =
        B.spins.comp (wrap k (a.1 + u)) a.2 x * f (A.map (translateSlot u)) x
      rw [ih, Spins.comp_apply, Spins.comp_apply, hwrap, hF]
  have h := hinv ⟨fun x => (w x : ℂ) * f A x, by fun_prop⟩
  change (∫ x, (w (F x) : ℂ) * f A (F x) ∂B.μ) = raw B.μ w (f A) at h
  simp only [hw, hf] at h
  exact congrArg (fun z : ℂ => (raw B.μ w 1)⁻¹ * z) h

-- Moving the whole word forward cancels the step on its reflected half.
private theorem shift_gram_word (w z : Future N) :
    (reflect (forward w) ++ advance 0 z).map (translateSlot (1,0)) =
      reflect w ++ advance 0 (forward z) := by
  simp [reflect, advance, forward, Function.comp_def, translateSlot, Prod.mk_add_mk]

variable [NeZero N] {M : Moments N}

-- Only the underlying periodic boxes are needed, without any rotor input.
private theorem word_boxes {β : ℝ} (hβ : 0 < β) (hN : 2 ≤ N) (o : Fin N)
    (L : SquareLimit M hβ) : Nonempty (Periodic M o hβ) := by
  obtain ⟨size, hg, hl⟩ := L
  exact ⟨productPeriodic hβ o (sphereCoord N) (sphereCoord_unit N) (sphereLaw N)
    (sphere_siteSymmetry hN) M size hg hl⟩

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

/-- The empty word represents the constant one in every periodic box. -/
theorem word_unit [CompleteSpace H] {β : ℝ} (hβ : 0 < β) (hN : 2 ≤ N) (o : Fin N)
    (L : SquareLimit M hβ) (S : WordSpace M H) : inner ℂ (S.v []) (S.v []) = 1 := by
  obtain ⟨P⟩ := word_boxes hβ hN o L
  rw [S.gram]
  change M [] = 1
  refine tendsto_nhds_unique_of_eventuallyEq (P.limit []) tendsto_const_nhds ?_
  exact Eventually.of_forall fun n =>
    expect_one (P.box n).μ _ ((torus (P.size n) β hβ).pos (P.box n).spins)

/-- The finite moment bound passes to the diagonal of the limiting Gram form. -/
theorem word_bound [CompleteSpace H] {β : ℝ} (hβ : 0 < β) (hN : 2 ≤ N) (o : Fin N)
    (L : SquareLimit M hβ) (S : WordSpace M H) : ∀ w, ‖S.v w‖ ≤ 1 := by
  obtain ⟨P⟩ := word_boxes hβ hN o L
  intro w
  rw [← abs_of_nonneg (norm_nonneg (S.v w)), ← sq_le_one_iff_abs_le_one,
    ← inner_self_eq_norm_sq (𝕜 := ℂ), inner_self_re_eq_norm, S.gram]
  exact le_of_tendsto (P.limit _).norm (Eventually.of_forall fun n =>
    norm_box_mom (P.box n) hβ _)

/-- A one-step time translation is symmetric on word vectors. -/
theorem shift_symmetric [CompleteSpace H] {β : ℝ} (hβ : 0 < β) (hN : 2 ≤ N) (o : Fin N)
    (L : SquareLimit M hβ) (S : WordSpace M H) :
    ∀ w z, inner ℂ (S.v (forward w)) (S.v z) = inner ℂ (S.v w) (S.v (forward z)) := by
  obtain ⟨P⟩ := word_boxes hβ hN o L
  intro w z
  rw [S.gram, S.gram, ← shift_gram_word]
  symm
  exact tendsto_nhds_unique_of_eventuallyEq (P.limit _) (P.limit _)
    (Eventually.of_forall fun n => box_word_shift (P.box n) hβ (1,0) _)

end Spin
