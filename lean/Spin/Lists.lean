-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Spin.Definitions
public import Spin.Imports
public import Spin.Plane
public import Spin.Inputs.Rotor
public import Spin.Finite
@[expose] public section
noncomputable section
open Filter Topology Finset
namespace Spin
open MeasureTheory

variable {N : ℕ} {V E X : Type} [Fintype E] [TopologicalSpace X] [CompactSpace X]
  [MeasurableSpace X] [BorelSpace X]

private theorem prod_positions {α Y : Type} [CommMonoid Y] (A : List α) (f : α → Y) :
    (∏ i : Fin A.length, f (A.get i)) = (A.map f).prod := by
  rw [← Fin.prod_ofFn, List.ofFn_comp' A.get f, List.ofFn_get]

/-- Label each occurrence separately, even when sites or coordinates repeat. -/
theorem finite_cov (G : Graph V E) (s : Spins N V X) (μ : Measure X) [IsProbabilityMeasure μ]
    (π : Site → V) (o : Fin N) (hN : 2 ≤ N) (hs : SignedSymmetry s μ)
    (hd : ∀ ι : Type, DAmbrosio ι G s μ o) : CovBound (finiteMom G s μ π) o := by
  intro A B t ht hp
  let slot : Fin A.length ⊕ Fin B.length → Slot N := Sum.elim A.get B.get
  let x := fun i => π (slot i).1
  let a := fun i => (slot i).2
  let I : Finset (Fin A.length ⊕ Fin B.length) := univ.map Function.Embedding.inl
  let J : Finset (Fin A.length ⊕ Fin B.length) := univ.map Function.Embedding.inr
  have hIJ : Disjoint I J := disjoint_map_inl_map_inr _ _
  have hpair : ∀ i ∈ I, ∀ j ∈ J, ‖twoPoint G s μ o (x i) (x j)‖ ≤ t := by
    intro i hi j hj
    obtain ⟨k, _, rfl⟩ := mem_map.mp hi
    obtain ⟨l, _, rfl⟩ := mem_map.mp hj
    change ‖twoPoint G s μ o (π (A.get k).1) (π (B.get l).1)‖ ≤ t
    simpa only [finiteMom, List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one,
      twoPoint] using hp (A.get k) (A.get_mem k) (B.get l) (B.get_mem l)
  let f := fun p : Slot N => s.comp (π p.1) p.2
  have hA : monomial s x a I = (A.map f).prod := by
    unfold monomial I
    rw [prod_map]
    exact prod_positions A f
  have hB : monomial s x a J = (B.map f).prod := by
    unfold monomial J
    rw [prod_map]
    exact prod_positions B f
  have hAB : monomial s x a (I ∪ J) = monomial s x a I * monomial s x a J := by
    unfold monomial
    rw [prod_union hIJ]
  have hcard : I.card + J.card = A.length + B.length := by simp [I, J]
  simpa only [finiteMom, List.map_append, List.prod_append, hAB, hA, hB, hcard] using
    mono_le G s μ o x hN hs (hd _) a I J hIJ t ht hpair

/-- The finitely many cross correlations eventually share any strict upper
bound above t. Pass to the limit in the moments, then let the bound decrease to t. -/
theorem cov_limit {N : ℕ} (F : ℕ → Moments N) (M : Moments N) (o : Fin N)
    (h : ∀ A, Tendsto (fun n => F n A) atTop (𝓝 (M A))) (hf : ∀ n, CovBound (F n) o) :
    CovBound M o := by
  intro A B t ht hp
  have hid : Tendsto (fun u : ℝ => u) (𝓝[>] t) (𝓝 t) := tendsto_id.mono_left nhdsWithin_le_nhds
  refine ge_of_tendsto (hid.const_mul (budget (A.length + B.length))) ?_
  filter_upwards [self_mem_nhdsWithin] with u hu
  change t < u at hu
  have pairs : ∀ᶠ n in atTop, ∀ p ∈ A, ∀ q ∈ B, ‖F n [(p.1,o),(q.1,o)]‖ ≤ u := by
    refine A.finite_toSet.eventually_all.mpr fun p hpA =>
      B.finite_toSet.eventually_all.mpr fun q hqB => ?_
    exact (h [(p.1,o),(q.1,o)]).norm.eventually_le_const ((hp p hpA q hqB).trans_lt hu)
  refine le_of_tendsto ((h (A ++ B)).sub ((h A).mul (h B))).norm ?_
  exact pairs.mono fun n hn => hf n A B u (ht.trans hu.le) hn

end Spin
