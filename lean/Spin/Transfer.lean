-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Spin.Definitions
public import Spin.Blocks
public import Spin.Sector
@[expose] public section
noncomputable section
open Filter Topology Finset
namespace Spin

open scoped InnerProductSpace

def single {N : ℕ} (i : Fin N) (u : ℤ := 0) : Future N := [((0,u),i)]

namespace Transfer
variable {N : ℕ} {M : Moments N} {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  (P : Transfer M H)

theorem constant (g : SpinMatrix N) (hg : Orthogonal g) : P.act g P.e = P.e := by
  simpa only [rotateWord, P.empty] using P.pullback g hg []

theorem linear (g : SpinMatrix N) (hg : Orthogonal g) (i : Fin N) :
    P.act g (P.v (single i)) = ∑ j, (g i j : ℂ) • P.v (single j) := by
  rw [P.pullback g hg]
  simp only [single, rotateWord]

theorem quadratic (g : SpinMatrix N) (hg : Orthogonal g) (R : ℕ) (i : Fin N) :
    P.act g (P.v (pairWord R i)) =
      ∑ j, ∑ k, ((g i j : ℂ) * g i k) • P.v [((0,0),j),((0,R),k)] := by
  rw [P.pullback g hg]
  simp only [pairWord, rotateWord, smul_sum, smul_smul]

theorem charge_sub : P.charged ≤ perp P.e := by
  apply Submodule.orthogonal_le
  exact Submodule.span_le.mpr <| Set.singleton_subset_iff.mpr (fun g hg => P.constant _ hg.1)

theorem charge_le [CompleteSpace H] : P.chargeNorm ≤ P.fullNorm := sector_mono _ P.charge_sub

theorem charge_inv (x : H) (hx : x ∈ P.charged) : P.T x ∈ P.charged := by
  intro y hy
  rw [← P.symm]
  exact hx _ (fun g hg => by rw [P.commute _ hg.1, hy g hg])

variable [CompleteSpace H]

theorem inv_inv (x : H) (hx : x ∈ P.invariant) : P.T x ∈ P.invariant := by
  refine ⟨?_, perp_inv P.T P.e P.vacuum P.symm x hx.2⟩
  intro g hg
  rw [P.commute _ hg.1, hx.1 g hg]

theorem probe_mem (R : ℕ) : probe P.e P.v R ∈ P.invariant := by
  exact ⟨fun g hg => probe_fixed _ _ _ _ (P.constant g hg.1) g hg.1 (P.quadratic g hg.1 R),
    probe_perp P.e P.v R P.unit⟩

end Transfer
end Spin
