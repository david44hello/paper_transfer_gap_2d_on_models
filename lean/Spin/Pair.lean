-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Spin.Definitions
public import Spin.Imports
@[expose] public section
noncomputable section
open Filter Topology Finset
namespace Spin

variable {N : ℕ} {X : Type} [TopologicalSpace X]

theorem pair_letters (E : C(X,ℂ) →ₗ[ℂ] ℂ) (o : Fin N) (s t : Fin N → C(X,ℂ))
    (v w : Fin N → ℝ) (hv : v o = 0) (hw : w o = 0)
    (he : ∀ i j, E (s i * t j) = if i = j then E (s o * t o) else 0) :
    E (letter o s v * letter o t w) =
      (((∑ i, v i * w i : ℝ) : ℂ) - 1) * E (s o * t o) := by
  have h (j : Fin N) :
      E (letter o s v * t j) =
        (v j : ℂ) * E (s o * t o) - Complex.I * E (s o * t j) := by
    unfold letter
    rw [sub_mul, map_sub, smul_mul_assoc, map_smul, smul_eq_mul,
      Finset.sum_mul, map_sum, Finset.sum_eq_single_of_mem j (Finset.mem_univ j)]
    · rw [smul_mul_assoc, map_smul, smul_eq_mul, he j j, ite_eq_left rfl]
    · intro i _ hij
      rw [smul_mul_assoc, map_smul, he i j, ite_eq_right hij, smul_zero]
  have hsum :
      E (letter o s v * (∑ i, (w i : ℂ) • t i)) =
        ((∑ i, v i * w i : ℝ) : ℂ) * E (s o * t o) := by
    rw [Finset.mul_sum, map_sum, Complex.ofReal_sum, Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro j _
    rw [mul_smul_comm, map_smul, smul_eq_mul, h j, Complex.ofReal_mul]
    by_cases hj : o = j
    · subst j
      simp [hw]
    · rw [he o j, ite_eq_right hj]
      ring
  change E (letter o s v * ((∑ i, (w i : ℂ) • t i) - Complex.I • t o)) = _
  rw [mul_sub, map_sub, hsum, mul_smul_comm, map_smul, smul_eq_mul, h o,
    hv, Complex.ofReal_zero, zero_mul, zero_sub, mul_neg,
    ← mul_assoc Complex.I, Complex.I_mul_I]
  ring

theorem mean_letter (E : C(X,ℂ) →ₗ[ℂ] ℂ) (o : Fin N) (s : Fin N → C(X,ℂ)) (v : Fin N → ℝ)
    (he : ∀ i, E (s i) = 0) : E (letter o s v) = 0 := by
  simp [letter, map_sum, map_smul, he]

end Spin
