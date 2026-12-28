-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Spin.Definitions
public import Spin.Imports
public import Spin.Torus
@[expose] public section
noncomputable section
open Filter Topology Finset
namespace Spin

open MeasureTheory

variable {N : ℕ} {Y : Type} [TopologicalSpace Y] [MeasurableSpace Y]

/-- Each signed permutation of the coordinates is realized on a single spin
by a map preserving its law. -/
def SiteSymmetry (c : Fin N → C(Y,ℝ)) (ν : Measure Y) : Prop :=
  ∀ (σ : Equiv.Perm (Fin N)) (ε : Fin N → ℝ), (∀ i, ε i ^ 2 = 1) →
    ∃ F : Y → Y, MeasurePreserving F ν ν ∧
      ∀ i y, c i (F y) = ε i * c (σ i) y

section
variable (V : Type) [Fintype V] (c : Fin N → C(Y,ℝ))
  (hc : ∀ y, ∑ i, c i y ^ 2 = 1) (ν : Measure Y) [IsProbabilityMeasure ν]

/-- Both the permutation and the signs can be chosen separately at every site. -/
theorem product_sitewise (hs : SiteSymmetry c ν)
    (σ : V → Equiv.Perm (Fin N)) (ε : V → Fin N → ℝ) (he : ∀ v i, ε v i ^ 2 = 1) :
    ∃ F : (V → Y) → (V → Y), MeasurePreserving F (productLaw V ν) (productLaw V ν) ∧
      ∀ v i x, (productSpins V c hc).coord v i (F x) =
        ε v i * (productSpins V c hc).coord v (σ v i) x := by
  choose T hT hcoord using fun v => hs (σ v) (ε v) (he v)
  exact ⟨fun x v => T v (x v),
    measurePreserving_pi (fun _ : V => ν) (fun _ : V => ν) (f := T) hT,
    fun v i x => hcoord v i (x v)⟩

-- The single-site maps need only be measurable, even for continuous test functions.
private theorem integral_preserved {X Z : Type} [TopologicalSpace X] [MeasurableSpace X]
    [BorelSpace X] [NormedAddCommGroup Z] [NormedSpace ℝ Z] [SecondCountableTopology Z]
    {μ : Measure X} {F : X → X} (hF : MeasurePreserving F μ μ) (f : C(X,Z)) :
    (∫ x, f (F x) ∂μ) = ∫ x, f x ∂μ := by
  rw [← integral_map_of_stronglyMeasurable hF.measurable f.continuous.stronglyMeasurable,
    hF.map_eq]

variable [BorelSpace Y] [SecondCountableTopology Y]

/-- Use the same signed permutation at all sites. -/
theorem product_signed (hs : SiteSymmetry c ν) :
    SignedSymmetry (productSpins V c hc) (productLaw V ν) := by
  intro σ ε he
  obtain ⟨F, hF, hcoord⟩ :=
    product_sitewise V c hc ν hs (fun _ => σ) (fun _ => ε) (fun _ => he)
  exact ⟨F, hcoord, fun f => integral_preserved hF f⟩

/-- Independently reflect the distinguished coordinate at any sites. -/
theorem product_localSigns (hs : SiteSymmetry c ν) (o : Fin N) :
    LocalSigns (productSpins V c hc) (productLaw V ν) o := by
  intro f
  let ε (v : V) (i : Fin N) := if i = o then isingSign (f v) else 1
  have he (v : V) (i : Fin N) : ε v i ^ 2 = 1 := by
    unfold ε
    split
    · cases f v <;> norm_num [isingSign]
    · exact one_pow _
  obtain ⟨F, hF, hcoord⟩ :=
    product_sitewise V c hc ν hs (fun _ => Equiv.refl _) ε he
  refine ⟨F, ?_, ?_, fun g => integral_preserved hF g⟩
  · intro v x
    simpa [ε] using hcoord v o x
  · intro v i hi x
    simpa [ε, hi] using hcoord v i x

/-- Reindexing the sites preserves the product since all marginals agree. -/
theorem product_permute (σ : Equiv.Perm V) :
    ∃ F : (V → Y) → (V → Y),
      (∀ v i x, (productSpins V c hc).coord v i (F x) =
        (productSpins V c hc).coord (σ v) i x) ∧
      ∀ f : C(V → Y,ℂ), (∫ x, f (F x) ∂productLaw V ν) = ∫ x, f x ∂productLaw V ν := by
  have hF : MeasurePreserving (fun (x : V → Y) v => x (σ v))
      (productLaw V ν) (productLaw V ν) :=
    measurePreserving_arrowCongr' (fun _ => ν) (fun _ => ν) σ.symm
      (MeasurableEquiv.refl Y) (fun _ => MeasurePreserving.id ν)
  exact ⟨fun x v => x (σ v), fun _ _ _ => rfl, fun f => integral_preserved hF f⟩

end

variable [BorelSpace Y] [SecondCountableTopology Y] [CompactSpace Y]

/-- A periodic square with independent reference spins of common law `ν`. -/
def productBox (k : ℕ) (o : Fin N) (c : Fin N → C(Y,ℝ))
    (hc : ∀ y, ∑ i, c i y ^ 2 = 1) (ν : Measure Y) [IsProbabilityMeasure ν]
    (hs : SiteSymmetry c ν) : Box N k o where
  X := Vertex k → Y
  spins := productSpins (Vertex k) c hc
  μ := productLaw (Vertex k) ν
  signed := product_signed (Vertex k) c hc ν hs
  localSigns := product_localSigns (Vertex k) c hc ν hs o
  permute := product_permute (Vertex k) c hc ν

theorem norm_box_mom {k : ℕ} {o : Fin N} {β : ℝ}
    (B : Box N k o) (hβ : 0 < β) (A : Word N) : ‖B.mom hβ A‖ ≤ 1 := by
  unfold Box.mom finiteMom
  apply expect_bound _ _ ((torus k β hβ).pos B.spins)
  intro x
  induction A with
  | nil => simp
  | cons p A ih =>
    rw [List.map_cons, List.prod_cons, mul_apply, norm_mul]
    refine le_trans (mul_le_of_le_one_left (norm_nonneg _) ?_) ih
    rw [Spins.comp_apply, Complex.norm_real, Real.norm_eq_abs, ← sq_le_one_iff_abs_le_one]
    exact (single_le_sum (f := fun i => B.spins.coord (wrap k p.1) i x ^ 2)
      (fun i _ => sq_nonneg _) (mem_univ p.2)).trans_eq (B.spins.unit _ _)

section
variable {β : ℝ} (hβ : 0 < β) (o : Fin N) (c : Fin N → C(Y,ℝ))
  (hc : ∀ y, ∑ i, c i y ^ 2 = 1) (ν : Measure Y) [IsProbabilityMeasure ν]
  (hs : SiteSymmetry c ν)

/-- A single subsequence suffices for all words since the set of words
is countable and each moment lies in the closed unit disk. -/
theorem exists_product_limit :
    ∃ (M : Moments N) (size : ℕ → ℕ), StrictMono size ∧
      ∀ A, Tendsto (fun n => (productBox (size n) o c hc ν hs).mom hβ A) atTop (𝓝 (M A)) := by
  let F (k : ℕ) := (productBox k o c hc ν hs).mom hβ
  let K := {m : Moments N | ∀ A, m A ∈ Metric.closedBall (0 : ℂ) 1}
  have hK : IsCompact K :=
    isCompact_pi_infinite (fun _ : Word N => isCompact_closedBall (0 : ℂ) 1)
  have hF (k : ℕ) : F k ∈ K := by
    intro A
    rw [Metric.mem_closedBall, dist_zero_right]
    exact norm_box_mom _ _ _
  obtain ⟨M, _, size, hsize, hlim⟩ := hK.tendsto_subseq hF
  exact ⟨M, size, hsize, tendsto_pi_nhds.mp hlim⟩

/-- Equip a given subsequential limit with the product boxes witnessing it. -/
def productPeriodic (M : Moments N) (size : ℕ → ℕ) (grows : Tendsto size atTop atTop)
    (limit : ∀ A, Tendsto (fun n => (productBox (size n) o c hc ν hs).mom hβ A)
      atTop (𝓝 (M A))) : Periodic M o hβ where
  size := size
  grows := grows
  box n := productBox (size n) o c hc ν hs
  limit := limit

end

/-- The finite-graph covariance estimate for the independent reference spins.
Only the single-site symmetry and the rotor input are needed. -/
theorem theorem_two_product {V E ι : Type} [Fintype V] [Fintype E] [DecidableEq ι]
    (G : Graph V E) (c : Fin N → C(Y,ℝ))
    (hc : ∀ y, ∑ i, c i y ^ 2 = 1) (ν : Measure Y) [IsProbabilityMeasure ν]
    (hs : SiteSymmetry c ν) (o : Fin N) (x : ι → V) (hN : 2 ≤ N)
    (hd : DAmbrosio ι G (productSpins V c hc) (productLaw V ν) o) (a : ι → Fin N)
    (I J : Finset ι) (hI : I.Nonempty) (hJ : J.Nonempty) (hIJ : Disjoint I J) :
    let s := productSpins V c hc
    let μ := productLaw V ν
    let M := fun S => expect μ (G.weight s) (monomial s x a S)
    let t := (I ×ˢ J).sup' (hI.product hJ)
      (fun p => ‖twoPoint G s μ o (x p.1) (x p.2)‖)
    ‖M (I ∪ J) - M I * M J‖ ≤ 64 ^ (I.card + J.card) *
        ((I.card + J.card).factorial : ℝ) * t :=
  theorem_two G (productSpins V c hc) (productLaw V ν) o x hN
    (product_signed V c hc ν hs) hd a I J hI hJ hIJ

end Spin
