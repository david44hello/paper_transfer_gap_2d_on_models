-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Spin.Realization
public import Spin.BondExpansion
@[expose] public section
noncomputable section
open Filter Topology Finset
namespace Spin

open MeasureTheory Bond
open scoped ComplexConjugate
variable {N : ℕ} {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

theorem rotate_inner_left (v : Future N → H) (g : SpinMatrix N) (w : Future N) (y : H) :
    inner ℂ (rotateWord g w v) y = rotateWord g w (fun t => inner ℂ (v t) y) := by
  induction w generalizing v with
  | nil => rfl
  | cons a w ih =>
    simp only [rotateWord, sum_inner, inner_smul_left, Complex.conj_ofReal, ih, smul_eq_mul]

theorem rotate_inner_right (v : Future N → H) (g : SpinMatrix N) (w : Future N) (y : H) :
    inner ℂ y (rotateWord g w v) = rotateWord g w (fun t => inner ℂ y (v t)) := by
  induction w generalizing v with
  | nil => rfl
  | cons a w ih => simp only [rotateWord, inner_sum, inner_smul_right, ih, smul_eq_mul]

theorem rotate_limit (g : SpinMatrix N) (w : Future N) (a : ℕ → Future N → ℂ)
    (v : Future N → ℂ) (h : ∀ t, Tendsto (fun n => a n t) atTop (𝓝 (v t))) :
    Tendsto (fun n => rotateWord g w (a n)) atTop (𝓝 (rotateWord g w v)) := by
  induction w generalizing a v with
  | nil => exact h []
  | cons x w ih =>
    simp only [rotateWord,smul_eq_mul]
    refine tendsto_finsetSum _ fun j _ => ?_
    exact (ih (fun n t => a n ((x.1,j) :: t)) _ (fun t => h ((x.1,j) :: t))).const_mul _

private theorem row_recover (g : SpinMatrix N) (hg : Orthogonal g) (u : Fin N → H) (k : Fin N) :
    ∑ i, (g i k : ℂ) • (∑ j, (g i j : ℂ) • u j) = u k := by
  simp_rw [Finset.smul_sum, smul_smul]
  rw [sum_comm]
  have hh (j : Fin N) : (∑ i, (g i k : ℂ) * g i j) = if k = j then 1 else 0 := by
    rw [← Complex.ofReal_one, ← Complex.ofReal_zero, ← apply_ite Complex.ofReal, ← hg k j,
      Complex.ofReal_sum]
    simp only [Complex.ofReal_mul]
  simp_rw [← Finset.sum_smul, hh]
  simp [ite_smul]

theorem rotated_dense (g : SpinMatrix N) (hg : Orthogonal g) (v : Future N → H)
    (hd : Dense ((Submodule.span ℂ (Set.range v)) : Set H)) :
    Dense ((Submodule.span ℂ (Set.range fun w => rotateWord g w v)) : Set H) := by
  let U := Submodule.span ℂ (Set.range fun w => rotateWord g w v)
  have hmem (w : Future N) (u : Future N → H) (hu : ∀ t, rotateWord g t u ∈ U) :
      u w ∈ U := by
    induction w generalizing u with
    | nil => exact hu []
    | cons x w ih =>
      refine ih (fun t => u (x :: t)) ?_
      intro t
      have hh := row_recover g hg (fun k => rotateWord g t (fun s => u ((x.1,k) :: s))) x.2
      rw [← show _ = rotateWord g t (fun s => u (x :: s)) from hh]
      exact U.sum_mem fun i _ => U.smul_mem _ (hu ((x.1,i) :: t))
  apply hd.mono
  apply SetLike.coe_subset_coe.mpr
  apply Submodule.span_le.mpr
  rintro _ ⟨w,rfl⟩
  exact hmem w v fun t => Submodule.subset_span ⟨t,rfl⟩

variable {k : ℕ}

def readWord (k : ℕ) (π : ℕ × ℤ → Site) (w : Future N) : C(Vertex k → UnitSpin N,ℂ) :=
  evalWord k (w.map fun a => (π a.1,a.2))

theorem rotate_eval (g : SpinMatrix N) (F : C(Vertex k → UnitSpin N, Vertex k → UnitSpin N))
    (hF : ∀ v i x, (sphereSites N (Vertex k)).comp v i (F x) =
      ∑ j, (g i j : ℂ) * (sphereSites N (Vertex k)).comp v j x)
    (π : ℕ × ℤ → Site) (w : Future N) (L : C(Vertex k → UnitSpin N,ℂ) →ₗ[ℂ] ℂ) :
    rotateWord g w (fun t => L (readWord k π t)) = L ((readWord k π w).comp F) := by
  induction w generalizing L with
  | nil =>
    rw [rotateWord]
    congr 1
  | cons a w ih =>
    let s := sphereSites N (Vertex k)
    let p := wrap k (π a.1)
    have hc (i : Fin N) (t : Future N) :
        readWord k π ((a.1,i) :: t) = s.comp p i * readWord k π t := by
      simp [readWord, evalWord, s, p]
    have htop : readWord k π (a :: w) = s.comp p a.2 * readWord k π w := hc a.2 w
    rw [rotateWord, htop]
    calc
      _ = ∑ j, (g a.2 j : ℂ) • L (s.comp p j * (readWord k π w).comp F) := by
        apply sum_congr rfl
        intro j _
        simp_rw [hc]
        exact congrArg ((g a.2 j : ℂ) • ·) (ih (L.comp (LinearMap.mulLeft ℂ (s.comp p j))))
      _ = _ := by
        simp_rw [← map_smul, ← map_sum]
        congr 1
        apply ContinuousMap.ext
        intro x
        simp only [s,sum_apply,smul_apply,smul_eq_mul,mul_apply,ContinuousMap.comp_apply,hF,
          Finset.sum_mul,mul_assoc]

end Spin
