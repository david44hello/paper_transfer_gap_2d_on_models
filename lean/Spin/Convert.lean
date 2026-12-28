-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Spin.Imports
@[expose] public section
noncomputable section
open Filter Topology Finset
namespace Spin

-- Convert charged letters to coordinates one factor at a time.

/-- A bound for a linear functional on all signed products survives replacing
each factor by a linear combination whose coefficients have total modulus at most one. -/
private theorem convert_prod_bound {ι A : Type} [DecidableEq ι] [CommSemiring A] [Algebra ℂ A]
    {U : ι → A} {C₀ : ι → Bool → A} {w : ι → Bool → ℂ}
    (hw : ∀ i, ‖w i true‖ + ‖w i false‖ ≤ 1)
    (hu : ∀ i, U i = w i true • C₀ i true + w i false • C₀ i false)
    {B : ℝ} (hB : 0 ≤ B) (S : Finset ι) (L : A →ₗ[ℂ] ℂ)
    (hb : ∀ s : ι → Bool, ‖L (∏ i ∈ S, C₀ i (s i))‖ ≤ B) :
    ‖L (∏ i ∈ S, U i)‖ ≤ B := by
  induction S using Finset.induction_on generalizing L with
  | empty => simpa only [prod_empty] using hb (fun _ => false)
  | @insert i S hi ih =>
    -- Fix the new sign and absorb its letter into the functional.
    have h (b : Bool) : ‖L (C₀ i b * ∏ j ∈ S, U j)‖ ≤ B := by
      refine ih (L.comp (LinearMap.mulLeft ℂ (C₀ i b))) ?_
      intro s
      have hp : (∏ j ∈ S, C₀ j (Function.update s i b j)) = ∏ j ∈ S, C₀ j (s j) := by
        refine prod_congr rfl ?_
        intro j hj
        rw [Function.update_of_ne (show j ≠ i from fun he => hi (he ▸ hj))]
      have hs := hb (Function.update s i b)
      rw [prod_insert hi, Function.update_self, hp] at hs
      exact hs
    rw [prod_insert hi, hu i, add_mul, smul_mul_assoc, smul_mul_assoc, map_add,
      map_smul, map_smul]
    refine (norm_add_le _ _).trans ?_
    rw [norm_smul, norm_smul]
    calc
      _ ≤ ‖w i true‖ * B + ‖w i false‖ * B :=
        add_le_add (mul_le_mul_of_nonneg_left (h true) (norm_nonneg _))
          (mul_le_mul_of_nonneg_left (h false) (norm_nonneg _))
      _ = (‖w i true‖ + ‖w i false‖) * B := (add_mul _ _ _).symm
      _ ≤ B := mul_le_of_le_one_left hB (hw i)

variable {X ι : Type} [TopologicalSpace X] [CompactSpace X] [DecidableEq ι]

/-- The coordinate conversion in Theorem 2.1 preserves a uniform charged covariance bound. -/
theorem convert_bound (E : C(X,ℂ) →ₗ[ℂ] ℂ) (I J : Finset ι) (hd : Disjoint I J)
    (U : ι → C(X,ℂ)) (C₀ : ι → Bool → C(X,ℂ)) (w : ι → Bool → ℂ)
    (hw : ∀ i, ‖w i true‖ + ‖w i false‖ ≤ 1)
    (hu : ∀ i, U i = w i true • C₀ i true + w i false • C₀ i false)
    (B : ℝ) (hB : 0 ≤ B)
    (hb : ∀ s : ι → Bool,
      ‖E (∏ i ∈ I ∪ J, C₀ i (s i)) - E (∏ i ∈ I, C₀ i (s i)) * E (∏ i ∈ J, C₀ i (s i))‖ ≤ B) :
    ‖E (∏ i ∈ I ∪ J, U i) - E (∏ i ∈ I, U i) * E (∏ i ∈ J, U i)‖ ≤ B := by
  let cov : C(X,ℂ) →ₗ[ℂ] C(X,ℂ) →ₗ[ℂ] ℂ :=
    (LinearMap.mul ℂ C(X,ℂ)).compr₂ E - (LinearMap.mul ℂ ℂ).compl₁₂ E E
  rw [prod_union hd]
  refine convert_prod_bound hw hu hB I (cov.flip (∏ j ∈ J, U j)) ?_
  intro s
  refine convert_prod_bound hw hu hB J (cov (∏ i ∈ I, C₀ i (s i))) ?_
  intro t
  -- Disjointness lets one sign assignment realize both choices.
  let u : ι → Bool := fun i => if i ∈ I then s i else t i
  have hI : (∏ i ∈ I, C₀ i (u i)) = ∏ i ∈ I, C₀ i (s i) :=
    prod_congr rfl fun i hi => congrArg (C₀ i) (ite_eq_left hi)
  have hJ : (∏ i ∈ J, C₀ i (u i)) = ∏ i ∈ J, C₀ i (t i) :=
    prod_congr rfl fun i hi =>
      congrArg (C₀ i) (ite_eq_right (Finset.disjoint_left.mp hd.symm hi))
  have h := hb u
  rw [prod_union hd, hI, hJ] at h
  exact h

end Spin
