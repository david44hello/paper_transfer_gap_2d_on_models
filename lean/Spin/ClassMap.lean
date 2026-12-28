-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Spin.BondExpansion
public import Spin.Linear
public import Mathlib.Analysis.Normed.Module.RCLike.Basic
public import Mathlib.Analysis.Normed.Operator.Extend
@[expose] public section
noncomputable section
open Filter Topology Finset
namespace Spin

open MeasureTheory
open scoped ComplexConjugate

theorem coordF_real (N : ℕ) (i : (ℕ × ℤ) × Fin N) (y : FutureSpace N) :
    (coordF N i y).im = 0 := rfl

theorem coordF_separates (N : ℕ) (y z : FutureSpace N) (hyz : y ≠ z) :
    ∃ i, coordF N i y ≠ coordF N i z := by
  by_contra! h
  apply hyz
  funext p
  apply Subtype.ext
  ext i
  exact Complex.ofReal_injective (h (p, i))

variable {N : ℕ}

open scoped Pointwise in
/-- In the sup norm the words themselves are total, before taking reflection classes. -/
theorem future_words_dense (N : ℕ) :
    Dense ((Submodule.span ℂ (Set.range (fun w : Future N => (w.map (coordF N)).prod))) :
      Set C(FutureSpace N, ℂ)) := by
  let B := StarAlgebra.adjoin ℂ (Set.range (coordF N))
  have hsep : B.SeparatesPoints := by
    intro y z hyz
    obtain ⟨i, hi⟩ := coordF_separates N y z hyz
    exact ⟨coordF N i, ⟨coordF N i, StarAlgebra.subset_adjoin ℂ _ ⟨i, rfl⟩, rfl⟩, hi⟩
  have hB : Dense (B : Set C(FutureSpace N, ℂ)) := by
    rw [dense_iff_closure_eq, ← StarSubalgebra.topologicalClosure_coe,
      ContinuousMap.starSubalgebra_topologicalClosure_eq_top_of_separatesPoints B hsep]
    rfl
  have hc (i) : star (coordF N i) = coordF N i := by
    ext1 y
    exact Complex.conj_eq_iff_im.mpr (coordF_real N i y)
  have hstar : star (Set.range (coordF N)) = Set.range (coordF N) := by
    rw [← Set.image_star, ← Set.range_comp]
    simp only [Function.comp_def, hc]
  refine hB.mono ?_
  change B.toSubalgebra.toSubmodule ≤ Submodule.span ℂ
    (Set.range (fun w : Future N => (w.map (coordF N)).prod))
  unfold B
  rw [StarAlgebra.adjoin_eq_span, hstar, Set.union_self, ← FreeMonoid.mrange_lift]
  apply Submodule.span_le.mpr
  rintro _ ⟨w, rfl⟩
  rw [FreeMonoid.lift_apply]
  exact Submodule.subset_span ⟨w.toList, rfl⟩

private theorem expect_le_sup {X : Type} [TopologicalSpace X] [CompactSpace X]
    [MeasurableSpace X] [BorelSpace X] (μ : Measure X) [IsProbabilityMeasure μ]
    (a : C(X, ℝ)) (ha : ∀ x, 0 < a x) (g : C(X, ℂ)) :
    ‖expect μ a g‖ ≤ ‖g‖ := by
  have h : ∀ f ∈ Metric.sphere (0 : C(X, ℂ)) 1, ‖expect μ a f‖ ≤ 1 := by
    intro f hf
    apply expect_bound μ a ha f
    exact (f.norm_le zero_le_one).mp (mem_sphere_zero_iff_norm.mp hf).le
  simpa only [div_one, one_mul] using
    (expect μ a).bound_of_sphere_bound zero_lt_one 1 h g

variable {I : Type} [Fintype I]

/-- Pulling a polynomial back along any choice of sites cannot increase its sup norm.
This applies both to the reflected and to the unreflected half of the torus. -/
private theorem wave_le_sup (k : ℕ) (φ : ℕ × ℤ → Site) (w : I → Future N) (c : I → ℂ) :
    ‖Bond.wave k (fun i => (w i).map fun p => (φ p.1, p.2)) c‖ ≤
      ‖∑ i, c i • ((w i).map (coordF N)).prod‖ := by
  let pull : C(Vertex k → UnitSpin N, FutureSpace N) :=
    ⟨fun x p => x (wrap k (φ p)), continuous_pi fun _ => continuous_apply _⟩
  let e := ContinuousMap.compRightAlgHom ℂ ℂ pull
  have he : e (∑ i, c i • ((w i).map (coordF N)).prod) =
      Bond.wave k (fun i => (w i).map fun p => (φ p.1, p.2)) c := by
    simp only [map_sum, map_smul, map_list_prod, Bond.wave, Bond.evalWord, List.map_map]
    rfl
  rw [← he]
  refine (ContinuousMap.norm_le _ (norm_nonneg _)).mpr fun x => ?_
  exact ContinuousMap.norm_coe_le_norm _ (pull x)

variable [NeZero N] {M : Moments N} {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

/-- On a finite square even repeated or wrapped sites give actual future configurations. -/
private theorem square_form_bound {β : ℝ} (hβ : 0 < β) (k : ℕ)
    (w : I → Future N) (c : I → ℂ) :
    let m := finiteMom (torus k β hβ) (sphereSites N (Vertex k))
      (productLaw (Vertex k) (sphereLaw N)) (wrap k)
    ‖∑ i, ∑ j, (conj (c i) * c j) * m (reflect (w i) ++ advance 0 (w j))‖ ≤
      ‖∑ i, c i • ((w i).map (coordF N)).prod‖ ^ 2 := by
  let u := Bond.wave k (fun i => reflect (w i)) c
  let v := Bond.wave k (fun i => advance 0 (w i)) c
  let P := ∑ i, c i • ((w i).map (coordF N)).prod
  have hu : ‖u‖ ≤ ‖P‖ := wave_le_sup k (fun p => (-(p.1 : ℤ), p.2)) w c
  have hv : ‖v‖ ≤ ‖P‖ := wave_le_sup k (fun p => ((p.1 : ℤ) + (0 : ℕ), p.2)) w c
  have hb := expect_le_sup (productLaw (Vertex k) (sphereLaw N)) _
    ((torus k β hβ).pos (sphereSites N (Vertex k))) (star u * v)
  have hprod : ‖star u * v‖ ≤ ‖P‖ ^ 2 := by
    refine (norm_mul_le _ _).trans ?_
    rw [norm_star u, sq]
    exact mul_le_mul hu hv (norm_nonneg _) (norm_nonneg _)
  unfold u v at hb
  rw [Bond.wave_expand] at hb
  exact hb.trans hprod

/-- The Gram norm of a formal sum is bounded by the sup norm of its polynomial.
In particular any two presentations of the same polynomial give the same class. -/
private theorem class_sum_bound {β : ℝ} (hβ : 0 < β) (L : SquareLimit M hβ)
    (S : WordSpace M H) (w : I → Future N) (c : I → ℂ) :
    ‖∑ i, c i • S.v (w i)‖ ≤ ‖∑ i, c i • ((w i).map (coordF N)).prod‖ := by
  obtain ⟨size, _, hl⟩ := L
  let F (k : ℕ) := finiteMom (torus k β hβ) (sphereSites N (Vertex k))
    (productLaw (Vertex k) (sphereLaw N)) (wrap k)
  let form (m : Moments N) :=
    ∑ i, ∑ j, (conj (c i) * c j) * m (reflect (w i) ++ advance 0 (w j))
  have hlim : Tendsto (fun n => form (F (size n))) atTop (𝓝 (form M)) := by
    unfold form
    refine tendsto_finsetSum _ fun i _ => tendsto_finsetSum _ fun j _ => ?_
    exact (hl (reflect (w i) ++ advance 0 (w j))).const_mul _
  have hgram : inner ℂ (∑ i, c i • S.v (w i)) (∑ i, c i • S.v (w i)) = form M := by
    rw [sum_inner]
    simp only [inner_sum]
    simp only [inner_smul_left]
    simp only [form, inner_smul_right, S.gram, mul_assoc]
  refine le_of_sq_le_sq ?_ (norm_nonneg _)
  rw [← inner_self_eq_norm_sq (𝕜 := ℂ), inner_self_re_eq_norm, hgram]
  exact le_of_tendsto hlim.norm (Eventually.of_forall fun n => square_form_bound hβ (size n) w c)

variable [CompleteSpace H]

/-- The reflection class map extends from coordinate polynomials to every continuous
observable of the future spins. Its range contains the dense span of word classes. -/
theorem class_map {β : ℝ} (hβ : 0 < β) (L : SquareLimit M hβ) (S : WordSpace M H) :
    ∃ Q : C(FutureSpace N,ℂ) →L[ℂ] H, DenseRange Q ∧
      ∀ w : Future N, Q ((w.map (coordF N)).prod) = S.v w := by
  let E := Finsupp.linearCombination ℂ (fun w : Future N => (w.map (coordF N)).prod)
  let V := Finsupp.linearCombination ℂ S.v
  have hd : DenseRange E := by
    change Dense ((LinearMap.range E) : Set C(FutureSpace N, ℂ))
    unfold E
    rw [Finsupp.range_linearCombination]
    exact future_words_dense N
  have hb (c : Future N →₀ ℂ) : ‖V c‖ ≤ 1 * ‖E c‖ := by
    simp only [V, E, Finsupp.linearCombination_apply, Finsupp.sum, one_mul,
      ← Finset.sum_coe_sort c.support]
    exact class_sum_bound hβ L S (fun w : c.support => w.val) (fun w => c w.val)
  let Q := V.extendOfNorm E
  have he (c : Future N →₀ ℂ) : Q (E c) = V c :=
    LinearMap.extendOfNorm_eq hd ⟨1, hb⟩ c
  have hQ (w : Future N) : Q ((w.map (coordF N)).prod) = S.v w := by
    simpa only [E, V, Finsupp.linearCombination_single, one_smul] using he (Finsupp.single w 1)
  refine ⟨Q, S.dense.mono ?_, hQ⟩
  change Submodule.span ℂ (Set.range S.v) ≤ LinearMap.range Q.toLinearMap
  apply Submodule.span_le.mpr
  rintro _ ⟨w, rfl⟩
  exact ⟨_, hQ w⟩

end Spin
