-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Spin.Walsh
public import Spin.Rayleigh
public import Spin.Determinant
@[expose] public section
noncomputable section
open Filter Topology Finset
namespace Spin

variable {ι : Type} [DecidableEq ι]

omit [DecidableEq ι] in
private theorem restricted_eval (K : Finset ι) (m : Finset ι → ℂ) (x y : ι → ℂ)
    (he : ∀ i ∈ K, x i = y i) : evalC K m x = evalC K m y := by
  refine sum_congr rfl fun S hS => congrArg (m S * ·) ?_
  exact prod_congr rfl fun i hi => he i (mem_powerset.mp hS hi)

/-- Perturb all remaining arguments into the upper half-plane. If the determinant
had the wrong sign the second variable would have a forbidden root nearby. -/
theorem ray_of_stable (m : Finset ι → ℝ)
    (hn : ∀ L : Finset ι, ∀ z : ι → ℂ, (∀ i ∈ L, 0 < (z i).im) → evalC L (fun S => m S) z ≠ 0)
    (K : Finset ι) (a b : ι) (ha : a ∉ K) (hb : b ∉ K) (hab : a ≠ b) (z : ι → ℝ) :
    evalSub K m z * evalSub K (fun S => m (insert a (insert b S))) z ≤
         evalSub K (fun S => m (insert a S)) z * evalSub K (fun S => m (insert b S)) z := by
  let w (n : ℕ) (i : ι) : ℂ := z i + Complex.I * (((n : ℝ)⁻¹ : ℝ) : ℂ)
  have hw (i : ι) : Tendsto (fun n => w n i) atTop (𝓝 (z i : ℂ)) := by
    have hi : Tendsto (fun n : ℕ => (n : ℝ)⁻¹) atTop (𝓝 0) :=
      tendsto_natCast_atTop_atTop.inv_tendsto_atTop
    simpa [w] using (tendsto_const_nhds (x := (z i : ℂ))).add
      ((tendsto_const_nhds (x := Complex.I)).mul (Complex.continuous_ofReal.continuousAt.tendsto.comp hi))
  have hm (f : Finset ι → ℝ) :
      Tendsto (fun n => evalC K (fun S => f S) (w n)) atTop (𝓝 (evalSub K f z : ℂ)) := by
    simp only [evalC, evalSub, Complex.ofReal_sum, Complex.ofReal_mul, Complex.ofReal_prod]
    exact tendsto_finsetSum _ fun S _ =>
      tendsto_const_nhds.mul (tendsto_finsetProd _ fun i _ => hw i)
  refine rayleigh_of_limits _ _ _ _ _ _ _ _ (hm m) (hm (fun S => m (insert a S)))
    (hm (fun S => m (insert b S))) (hm (fun S => m (insert a (insert b S)))) ?_
  filter_upwards [eventually_gt_atTop (0 : ℕ)] with n hn'
  intro y hy
  let u (i : ι) : ℂ := if i = a then Complex.I else if i = b then y else w n i
  have hu (i : ι) : 0 < (u i).im := by
    unfold u
    split
    · simp
    split
    · exact hy
    · simp [w, hn']
  have hx := hn (insert a (insert b K)) u fun i _ => hu i
  have hr (f : Finset ι → ℂ) : evalC K f u = evalC K f (w n) := by
    refine restricted_eval _ _ _ _ fun i hi => ?_
    simp [u, ne_of_mem_of_not_mem hi ha, ne_of_mem_of_not_mem hi hb]
  rw [expand_two _ _ _ _ ha hb hab] at hx
  simp only [hr, show u a = Complex.I by simp [u], show u b = y by simp [u, Ne.symm hab]] at hx
  exact hx

end Spin
