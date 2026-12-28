-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Spin.Imports
@[expose] public section
noncomputable section
open Filter Topology Finset
namespace Spin

variable {ι : Type} [DecidableEq ι]
def evalC (L : Finset ι) (m : Finset ι → ℂ) (z : ι → ℂ) : ℂ := ∑ S ∈ L.powerset, m S * ∏ i ∈ S, z i

private theorem evalC_insert (m : Finset ι → ℂ) (K : Finset ι) (a : ι)
    (ha : a ∉ K) (z : ι → ℂ) :
    evalC (insert a K) m z =
      evalC K m z + z a * evalC K (fun S => m (insert a S)) z := by
  classical
  have hnot : ∀ S ∈ K.powerset, a ∉ S := by
    intro S hS haS
    exact ha ((Finset.mem_powerset.mp hS) haS)
  have hdisj : Disjoint K.powerset (K.powerset.image (insert a)) := by
    refine Finset.disjoint_left.mpr ?_
    intro S hS hSi
    obtain ⟨T, hT, rfl⟩ := Finset.mem_image.mp hSi
    exact hnot _ hS (Finset.mem_insert_self _ _)
  have hinj :
      ∀ S ∈ K.powerset, ∀ T ∈ K.powerset,
        insert a S = insert a T → S = T := by
    intro S hS T hT hST
    apply Finset.ext
    intro i
    by_cases hi : i = a
    · subst i
      simp [hnot S hS, hnot T hT]
    · have hm : i ∈ insert a S ↔ i ∈ insert a T := by
        rw [hST]
      simpa [Finset.mem_insert, hi, Ne.symm hi] using hm
  unfold evalC
  rw [Finset.powerset_insert, Finset.sum_union hdisj, Finset.sum_image hinj]
  congr 1
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro S hS
  rw [Finset.prod_insert (hnot S hS)]
  ring

theorem expand_two (m : Finset ι → ℂ) (K : Finset ι) (a b : ι)
    (ha : a ∉ K) (hb : b ∉ K) (hab : a ≠ b) (z : ι → ℂ) :
    evalC (insert a (insert b K)) m z =
      evalC K m z + z a * evalC K (fun S => m (insert a S)) z +
        z b * evalC K (fun S => m (insert b S)) z +
        z a * z b * evalC K (fun S => m (insert a (insert b S))) z := by
  have ha' : a ∉ insert b K := by
    simp [ha, hab]
  rw [evalC_insert m (insert b K) a ha' z,
    evalC_insert m K b hb z,
    evalC_insert (fun S => m (insert a S)) K b hb z]
  ring

end Spin
