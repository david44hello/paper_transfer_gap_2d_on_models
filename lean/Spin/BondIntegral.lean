-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Spin.BondSplit
public import Spin.KernelPos
@[expose] public section
noncomputable section
open Filter Topology Finset
namespace Spin

open MeasureTheory
open scoped ComplexConjugate
namespace Bond
variable {k N : ℕ} [NeZero N]

/-- The interaction across the two cuts is a positive kernel. The factors
within each half may be absorbed into the corresponding test function. -/
theorem positive_integral {β : ℝ} (hβ : 0 < β)
    (F G : C(Vertex k → UnitSpin N,ℂ)) (f : C(Half k N,ℂ))
    (hl : ∀ z, F (stitch k N z) = f z.1) (hr : ∀ z, G (stitch k N z) = f z.2) :
    (raw (productLaw (Vertex k) (sphereLaw N))
      ((torus k β hβ).weight (sphereSites N (Vertex k))) (star F * G)).re ≥ 0 := by
  let μ := productLaw (Side k) (sphereLaw N)
  let a : C(Half k N,ℝ) := ⟨energy β, energy_cont _⟩
  let g : C(Half k N,ℂ) := ⟨fun x => f x * (Real.exp (a x) : ℂ), by fun_prop⟩
  let l (x : Vertex k → UnitSpin N) : ℂ :=
    (((torus k β hβ).weight (sphereSites N (Vertex k))) x : ℂ) * (star F * G) x
  have eq (z : Half k N × Half k N) :
      l (stitch k N z) = conj (g z.1) * g z.2 *
        (Real.exp (∑ i, β * boundary i z.1 * boundary i z.2) : ℂ) := by
    change (Real.exp (∑ e, (torus k β hβ).bond (sphereSites N (Vertex k)) e
        (stitch k N z)) : ℂ) * (conj (F (stitch k N z)) * G (stitch k N z)) = _
    rw [energy_split, hl, hr, Real.exp_add, Real.exp_add]
    simp only [cross, g, a, ContinuousMap.coe_mk, Complex.ofReal_mul, map_mul, Complex.conj_ofReal]
    ring
  change 0 ≤ (∫ x, l x ∂productLaw (Vertex k) (sphereLaw N)).re
  rw [← (stitch_law (k := k) (N := N)).integral_comp (stitch k N).measurableEmbedding l]
  simp_rw [eq]
  exact exp_kernel_pos μ boundary β hβ.le g

end Bond
end Spin
