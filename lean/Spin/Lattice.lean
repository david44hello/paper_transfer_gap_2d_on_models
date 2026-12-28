-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Spin.Definitions
public import Spin.Imports
public import Spin.Free
public import Spin.Exchange
@[expose] public section
noncomputable section
open Filter Topology Finset
namespace Spin


namespace SquareBond

theorem mem_incident {e : SquareBond} {d : Finset Site} :
    e ∈ incident d ↔ e.1 ∈ d ∨ target e ∈ d := by
  simp only [incident, mem_union, mem_image, mem_product, mem_univ, and_true]
  refine or_congr Iff.rfl ⟨?_, ?_⟩
  · rintro ⟨a, ha, rfl⟩
    simpa [target] using ha
  · intro he
    exact ⟨(target e, e.2), he, by simp [target]⟩

def shift (p : Site) (e : SquareBond) : SquareBond := (p + e.1, e.2)

private theorem shift_leftInverse (p : Site) :
    Function.LeftInverse (shift (-p)) (shift p) := by
  intro e
  simp [shift]

end SquareBond

/-- The conditional region together with all endpoints of its incident bonds. -/
def neighborhood (d : Finset Site) : Finset Site :=
  d ∪ ((SquareBond.incident d).image Prod.fst ∪ (SquareBond.incident d).image SquareBond.target)

variable {Y : Type} [TopologicalSpace Y]

@[simp] theorem translateConfig_apply (p : Site) (x : Site → Y) (i : Site) :
    translateConfig p x i = x (p + i) := rfl

namespace SquareBond

/-- View the square from p, so that the conditional region stays fixed. -/
private theorem incident_subset {d : Finset Site} {n : ℕ} {p : Site}
    (hp : ∀ z ∈ neighborhood d, p + z ∈ square n 0) :
    incident d ⊆ (inside n).image (shift (-p)) := by
  intro e he
  have hs : e.1 ∈ neighborhood d :=
    mem_union.mpr (.inr (mem_union.mpr (.inl (mem_image_of_mem Prod.fst he))))
  have ht : target e ∈ neighborhood d :=
    mem_union.mpr (.inr (mem_union.mpr (.inr (mem_image_of_mem target he))))
  refine mem_image.mpr ⟨shift p e, ?_, shift_leftInverse p e⟩
  refine mem_filter.mpr ⟨mem_product.mpr ⟨hp _ hs, mem_univ _⟩, ?_⟩
  simpa only [shift, target, add_assoc] using hp _ ht

theorem weight_apply (A : C(Y × Y, ℝ)) (s : Finset SquareBond) (x : Site → Y) :
    weight A s x = Real.exp (∑ e ∈ s, value A x e) := rfl

private theorem weight_translate (A : C(Y × Y, ℝ)) (s : Finset SquareBond)
    (q : Site) (x : Site → Y) :
    weight A s (translateConfig q x) = weight A (s.image (shift q)) x := by
  rw [weight_apply, weight_apply, sum_image (shift_leftInverse q).injective.injOn]
  simp only [value, translateConfig_apply, shift, target, add_assoc]

/-- Off the incident bonds both spins remain fixed under replacement on d. -/
private theorem weight_mix (A : C(Y × Y, ℝ)) {d : Finset Site} {s : Finset SquareBond}
    (h : incident d ⊆ s) (x y : Site → Y) :
    weight A s x * weight A (incident d) (mix d x y) =
    weight A s (mix d x y) * weight A (incident d) x := by
  have hrest : (∑ e ∈ s \ incident d, value A x e) =
      ∑ e ∈ s \ incident d, value A (mix d x y) e := by
    apply sum_congr rfl
    intro e he
    have hout := (mem_sdiff.mp he).2
    rw [mem_incident, not_or] at hout
    simp only [value, mix, ite_eq_right hout.1, ite_eq_right hout.2]
  simp only [weight_apply, ← Real.exp_add]
  rw [← sum_sdiff (f := value A x) h, ← sum_sdiff (f := value A (mix d x y)) h,
    hrest, add_right_comm]

end SquareBond

theorem localWeight_pos (A : C(Y × Y, ℝ)) (d : Finset Site) (x : Site → Y) :
    0 < localWeight A d x := Real.exp_pos _

theorem freeWeight_pos (A : C(Y × Y, ℝ)) (n : ℕ) (x : Site → Y) :
    0 < freeWeight A n x := Real.exp_pos _

theorem weight_ratio (A : C(Y × Y, ℝ)) (d : Finset Site) (n : ℕ) (p : Site)
    (hp : ∀ z ∈ neighborhood d, p + z ∈ square n 0) (x y : Site → Y) :
    freeWeight A n (translateConfig (-p) x) * localWeight A d (mix d x y) =
    freeWeight A n (translateConfig (-p) (mix d x y)) * localWeight A d x := by
  rw [freeWeight, SquareBond.weight_translate, SquareBond.weight_translate]
  exact SquareBond.weight_mix A (SquareBond.incident_subset hp) x y

end Spin
