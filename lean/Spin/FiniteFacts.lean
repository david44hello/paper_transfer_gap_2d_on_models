-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Spin.Imports
public import Spin.Plane
public import Spin.Symmetry
public import Spin.Lists
@[expose] public section
noncomputable section
open Filter Topology Finset
namespace Spin
open MeasureTheory

variable {N : ℕ} {V E X : Type} [Fintype E] [TopologicalSpace X] [CompactSpace X]
  [MeasurableSpace X] [BorelSpace X]

-- The diagonal second moments are equal and their sum is the expectation of one.
private theorem coord_variance (G : Graph V E) (s : Spins N V X) (μ : Measure X)
    [IsProbabilityMeasure μ] (o : Fin N) (hs : SignedSymmetry s μ) (u : V) :
    expect μ (G.weight s) (s.comp u o * s.comp u o) = (N : ℂ)⁻¹ := by
  have hunit : (∑ i, s.comp u i * s.comp u i) = 1 := by
    apply ContinuousMap.ext
    intro x
    simpa only [sum_apply, mul_apply, Spins.comp_apply, one_apply, sq, Complex.ofReal_sum,
      Complex.ofReal_mul, Complex.ofReal_one] using congrArg Complex.ofReal (s.unit u x)
  apply eq_inv_of_mul_eq_one_right
  calc
    _ = ∑ _i : Fin N, expect μ (G.weight s) (s.comp u o * s.comp u o) := by
      simp [nsmul_eq_mul]
    _ = ∑ i, expect μ (G.weight s) (s.comp u i * s.comp u i) := by
      refine sum_congr rfl fun i _ => ?_
      rw [coord_pair G s μ hs o u u i i, ite_eq_left rfl]
    _ = 1 := by rw [← map_sum, hunit, expect_one μ _ (G.pos s)]

private theorem coord_pair_real (G : Graph V E) (s : Spins N V X) (μ : Measure X)
    [IsProbabilityMeasure μ] (o : Fin N) (u v : V) :
    (expect μ (G.weight s) (s.comp u o * s.comp v o)).im = 0 := by
  change ((∫ x, (G.weight s x : ℂ) * 1 ∂μ)⁻¹ *
    ∫ x, (G.weight s x : ℂ) * ((s.coord u o x : ℂ) * (s.coord v o x : ℂ)) ∂μ).im = 0
  simp only [mul_one, ← Complex.ofReal_mul, integral_complex_ofReal, ← Complex.ofReal_inv,
    Complex.ofReal_im]

/-- Elementary moment identities for the finite Gibbs law, allowing repeated sites. -/
theorem finite_facts (G : Graph V E) (s : Spins N V X) (μ : Measure X) [IsProbabilityMeasure μ]
    (π : Site → V) (o : Fin N) (hs : SignedSymmetry s μ) :
    let M := finiteMom G s μ π
    (∀ A B : Word N, A.Perm B → M A = M B) ∧
    (∀ p : Site, M [(p,o)] = 0) ∧
    (∀ (p q : Site) (i j : Fin N), M [(p,i),(q,j)] = if i = j then M [(p,o),(q,o)] else 0) ∧
    (∀ p : Site, M [(p,o),(p,o)] = ((N : ℂ)⁻¹)) ∧
    (∀ p q : Site, (M [(p,o),(q,o)]).im = 0) := by
  simp only [finiteMom, List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one]
  refine ⟨?_, fun p => coord_zero G s μ hs (π p) o,
    fun p q => coord_pair G s μ hs o (π p) (π q),
    fun p => coord_variance G s μ o hs (π p),
    fun p q => coord_pair_real G s μ o (π p) (π q)⟩
  intro A B h
  exact congrArg (expect μ (G.weight s)) (h.map (fun p => s.comp (π p.1) p.2)).prod_eq

end Spin
