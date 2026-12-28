-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Mathlib.Analysis.InnerProductSpace.Reproducing
public import Spin.Realization
@[expose] public section
noncomputable section
open Filter Topology Finset
namespace Spin

open scoped ComplexConjugate

/-- In a scalar RKHS the kernel functions at the scalar 1 already span densely. -/
private theorem gram_dense {A H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] [RKHS ℂ H A ℂ] :
    Dense ((Submodule.span ℂ (Set.range fun a : A => RKHS.kerFun H a (1 : ℂ))) : Set H) := by
  apply Submodule.dense_iff_topologicalClosure_eq_top.mpr
  apply top_unique
  rw [← RKHS.kerFun_dense H]
  apply Submodule.topologicalClosure_mono
  apply Submodule.span_le.mpr
  rintro _ ⟨a, z, rfl⟩
  have h : RKHS.kerFun H a z = z • RKHS.kerFun H a (1 : ℂ) := by
    rw [← map_smul, smul_eq_mul, mul_one]
  rw [h]
  exact Submodule.smul_mem _ z (Submodule.subset_span ⟨a, rfl⟩)

/-- Realize a Hermitian positive semidefinite kernel by vectors whose span is dense
in a Hilbert space, allowing arbitrary null relations among the vectors. -/
theorem gram_completion {A : Type} (K : A → A → ℂ)
    (hs : ∀ a b, conj (K a b) = K b a)
    (hp : ∀ (I : Type) [Fintype I] (w : I → A) (c : I → ℂ),
      0 ≤ (∑ i, ∑ j, (conj (c i) * c j) * K (w i) (w j)).re) :
    ∃ (H : Type) (_ : NormedAddCommGroup H) (_ : InnerProductSpace ℂ H) (_ : CompleteSpace H),
      ∃ v : A → H, (∀ a b, inner ℂ (v a) (v b) = K a b) ∧
        Dense ((Submodule.span ℂ (Set.range v)) : Set H) := by
  -- Let the kernel act by scalar multiplication on ℂ.
  let M : Matrix A A (ℂ →L[ℂ] ℂ) := .of fun a b => K a b • (1 : ℂ →L[ℂ] ℂ)
  have : Fact M.PosSemidef := by
    refine ⟨RKHS.posSemidef_iff_re_sum_kernel'.mpr ⟨Matrix.IsHermitian.ext ?_, ?_⟩⟩
    · intro a b
      simp only [M, Matrix.of_apply, star_smul, star_one, RCLike.star_def, hs]
    · intro f
      have term (a b : A) (z w : ℂ) :
          inner ℂ (M b a z) w = (conj z * w) * K a b := by
        change inner ℂ (K b a * z) w = _
        rw [RCLike.inner_apply, map_mul, hs]
        ac_rfl
      simp only [Finsupp.sum, term, ← Finset.sum_coe_sort f.support]
      exact hp (↥f.support) (fun a => a.val) (fun a => f a.val)
  refine ⟨RKHS.OfKernel M, inferInstance, inferInstance, inferInstance,
    fun a => RKHS.kerFun (RKHS.OfKernel M) a (1 : ℂ), ?_, gram_dense⟩
  intro a b
  rw [RKHS.kerFun_inner, RKHS.kerFun_apply, RKHS.OfKernel.kernel_ofKernel]
  simp [M, RCLike.inner_apply]

/-- Specialize the completion to the site-reflection form on future words. -/
theorem wordSpace_of_reflectionPositive {N : ℕ} (M : Moments N)
    (hs : ∀ w z : Future N, conj (M (reflect w ++ advance 0 z)) = M (reflect z ++ advance 0 w))
    (hp : ReflectionPositive M 0) :
    ∃ (H : Type) (_ : NormedAddCommGroup H) (_ : InnerProductSpace ℂ H) (_ : CompleteSpace H),
      Nonempty (WordSpace M H) := by
  obtain ⟨H, g, p, t, v, hv, hd⟩ :=
    gram_completion (fun w z : Future N => M (reflect w ++ advance 0 z)) hs hp
  exact ⟨H, g, p, t, ⟨⟨v, hv, hd⟩⟩⟩

end Spin
