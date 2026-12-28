-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Spin.LocalForm
public import Spin.L2Approx
public import Spin.ClassMap
@[expose] public section
noncomputable section
open Filter Topology Finset
namespace Spin

variable {N : ℕ} [NeZero N] {M : Moments N} {β : ℝ}
    {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- Section 3, density for the original bounded-local completion. For N ≥ 1, given any
site-reflection transfer realization for a periodic limit at β > 0 and its
bounded measurable local class map, the word vectors span densely and a
continuous class map with dense range exists on the same Hilbert space. -/
theorem bounded_local_completion (hβ : 0 < β) (L : SquareLimit M hβ)
    (P : Transfer M H) (B : LocalCompletion P) :
    Dense ((Submodule.span ℂ (Set.range P.v)) : Set H) ∧ Nonempty (Completion P) := by
  have hd : Dense ((Submodule.span ℂ (Set.range P.v)) : Set H) := by
    have hsub : B.q '' {f | Local f} ⊆ closure ((Submodule.span ℂ (Set.range P.v)) : Set H) := by
      rintro _ ⟨f,hf,rfl⟩
      change Local f at hf
      rw [Metric.mem_closure_iff]
      intro ε he
      obtain ⟨g,hg,he'⟩ := approximate_dense B.marginals _ (future_words_dense N) f
        hf.1 hf.2.1 (ε ^ 2) (pow_pos he 2)
      obtain ⟨hl,hv⟩ := B.span_image g hg
      refine ⟨B.q g,hv,?_⟩
      have hdiff : B.q (f - g) = B.q f - B.q g := by
        have hm : Local ((-1 : ℂ) • (g : FutureSpace N → ℂ)) := by
          have h0 : Local (0 : FutureSpace N → ℂ) :=
            local_continuous (N := N) 0 ∅ fun _ _ _ => rfl
          simpa only [neg_one_smul, zero_sub] using local_diff h0 hl
        rw [sub_eq_add_neg, ← neg_one_smul ℂ (g : FutureSpace N → ℂ),
          B.add _ _ hf hm, B.smul _ _ hl, neg_one_smul, sub_eq_add_neg]
      have hlt := (B.class_bound (local_diff hf hl)).trans_lt he'
      rw [hdiff] at hlt
      rw [dist_eq_norm]
      exact lt_of_pow_lt_pow_left₀ 2 he.le hlt
    exact fun x => (closure_minimal hsub isClosed_closure) (B.total x)
  let S : WordSpace M H := {
    v := P.v
    gram := fun w z => by simpa using P.reflect_form w z 0
    dense := hd }
  obtain ⟨Q,hQ,hw⟩ := class_map hβ L S
  exact ⟨hd,⟨{
    Y := FutureSpace N
    c := coordF N
    real_coord := coordF_real N
    separates := coordF_separates N
    Q := Q
    dense := hQ
    project := hw }⟩⟩

end Spin
