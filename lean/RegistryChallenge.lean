-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Mathlib.MeasureTheory.Constructions.HaarToSphere
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
public import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
public import Mathlib.Probability.ProductMeasure
@[expose] public section
noncomputable section
open Filter Topology Finset
namespace Spin

section
open MeasureTheory

/-- Coordinates of a family of unit spins on a topological configuration space. -/
structure Spins (N : ℕ) (V X : Type) [TopologicalSpace X] where
  coord : V → Fin N → C(X,ℝ)
  unit : ∀ v x, ∑ i, coord v i x ^ 2 = 1

/-- An edge list indexed by E, finite when E is finite. Edges may repeat. -/
structure Graph (V E : Type) where
  src : E → V
  dst : E → V
  coupling : E → ℝ
  ferro : ∀ e, 0 ≤ coupling e

variable {N : ℕ} {V E X : Type} [TopologicalSpace X]

def Spins.comp (s : Spins N V X) (v : V) (i : Fin N) : C(X,ℂ) :=
  ⟨fun x => s.coord v i x, by fun_prop⟩

def Spins.dot (s : Spins N V X) (v u : V) : C(X,ℝ) :=
  ∑ i, s.coord v i * s.coord u i

def Graph.bond (G : Graph V E) (s : Spins N V X) (e : E) : C(X,ℝ) :=
  G.coupling e • s.dot (G.src e) (G.dst e)

variable [Fintype E]

def Graph.weight (G : Graph V E) (s : Spins N V X) : C(X,ℝ) :=
  ⟨fun x => Real.exp (∑ e, G.bond s e x), by fun_prop⟩

def Graph.approx (G : Graph V E) (s : Spins N V X) (n : ℕ) : C(X,ℝ) :=
  ⟨fun x => ∏ e, (1 + G.bond s e x / (n : ℝ)) ^ n, by fun_prop⟩
end

section
open MeasureTheory

variable {X : Type} [TopologicalSpace X] [CompactSpace X] [MeasurableSpace X] [BorelSpace X]

theorem integrableOfContinuous {E : Type} [NormedAddCommGroup E]
    [SecondCountableTopology E] (μ : Measure X) [IsFiniteMeasure μ]
    {f : X → E} (hf : Continuous f) : Integrable f μ := by
  let F : C(X, E) := ⟨f, hf⟩
  exact (integrable_const (μ := μ) ‖F‖).mono' hf.aestronglyMeasurable
    (Eventually.of_forall fun x => F.norm_coe_le_norm x)

def raw (μ : Measure X) [IsFiniteMeasure μ] (w : C(X,ℝ)) : C(X,ℂ) →ₗ[ℂ] ℂ where
  toFun g := ∫ x, (w x : ℂ) * g x ∂μ
  map_add' f g := by
    have hi (u : C(X,ℂ)) : Integrable (fun x => (w x : ℂ) * u x) μ :=
      integrableOfContinuous μ ((Complex.continuous_ofReal.comp w.continuous).mul u.continuous)
    simp only [add_apply, mul_add]
    exact integral_add (hi f) (hi g)
  map_smul' c g := by
    change (∫ x, (w x : ℂ) * (c * g x) ∂μ) =
      c * (∫ x, (w x : ℂ) * g x ∂μ)
    rw [← integral_const_mul]
    exact integral_congr_ae (Eventually.of_forall fun x => mul_left_comm _ _ _)

def expect (μ : Measure X) [IsFiniteMeasure μ] (w : C(X,ℝ)) : C(X,ℂ) →ₗ[ℂ] ℂ :=
  (raw μ w 1)⁻¹ • raw μ w
end

section
variable {N : ℕ} {X : Type} [TopologicalSpace X]

def letter (o : Fin N) (s : Fin N → C(X,ℂ)) (v : Fin N → ℝ) : C(X,ℂ) :=
  (∑ i, (v i : ℂ) • s i) - Complex.I • s o
end

section
open MeasureTheory

variable {N : ℕ} {V E X ι : Type} [Fintype E]
  [TopologicalSpace X] [CompactSpace X] [MeasurableSpace X] [BorelSpace X]
  [DecidableEq ι]

/-- D'Ambrosio, Theorem 5.1, restricted to identity rotations, common edge
exponent n, and unit field exponents. The fields have the form eₒ + i v with
v perpendicular to eₒ and of norm at most one. The theorem applies to the
product of uniform sphere measures, with distinct labels allowed at one site. -/
def DAmbrosio (ι : Type) (G : Graph V E) (s : Spins N V X) (μ : Measure X)
    [IsProbabilityMeasure μ] (o : Fin N) : Prop :=
  2 ≤ N → ∀ n : ℕ, 0 < n → (∀ e, 0 ≤ G.coupling e / n ∧ G.coupling e / n ≤ 1) →
    ∀ (L : Finset ι) (x : ι → V) (v : ι → Fin N → ℝ),
      (∀ i, v i o = 0) → (∀ i, ∑ a, v i a ^ 2 ≤ 1) →
      ∀ ζ : ι → ℂ, (∀ i ∈ L, 0 < (ζ i).re) →
        raw μ (G.approx s n)
          (∏ i ∈ L, (1 + ζ i • (s.comp (x i) o +
              Complex.I • (∑ a, (v i a : ℂ) • s.comp (x i) a)))) ≠ 0

def moment (G : Graph V E) (s : Spins N V X) (μ : Measure X) [IsProbabilityMeasure μ]
    (o : Fin N) (x : ι → V) (v : ι → Fin N → ℝ) (S : Finset ι) : ℂ :=
  expect μ (G.weight s) (∏ i ∈ S, letter o (s.comp (x i)) (v i))

def monomial (s : Spins N V X) (x : ι → V) (a : ι → Fin N) (S : Finset ι) : C(X,ℂ) :=
  ∏ i ∈ S, s.comp (x i) (a i)

def twoPoint (G : Graph V E) (s : Spins N V X) (μ : Measure X) [IsProbabilityMeasure μ]
    (o : Fin N) (u v : V) : ℂ :=
  expect μ (G.weight s) (s.comp u o * s.comp v o)
end

section
variable {ι : Type} [DecidableEq ι]

def evalSub (K : Finset ι) (f : Finset ι → ℝ) (z : ι → ℝ) : ℝ :=
  ∑ S ∈ K.powerset, f S * ∏ i ∈ S, z i
end

section
variable {ι : Type} [DecidableEq ι]

def poly (L : Finset ι) (m : Finset ι → ℂ) (z : ι → ℂ) : ℂ :=
  ∑ S ∈ L.powerset, m S * ∏ i ∈ S, z i
end

section
abbrev Site := ℤ × ℤ

abbrev Slot (N : ℕ) := Site × Fin N

abbrev Word (N : ℕ) := List (Slot N)

abbrev Future (N : ℕ) := List ((ℕ × ℤ) × Fin N)

abbrev Moments (N : ℕ) := Word N → ℂ

variable {N : ℕ}

def reflect (w : Future N) : Word N :=
  w.map fun p => ((-(p.1.1 : ℤ),p.1.2),p.2)

def advance (n : ℕ) (w : Future N) : Word N :=
  w.map fun p => (((p.1.1 : ℤ) + n,p.1.2),p.2)

def axial (M : Moments N) (o : Fin N) (n : ℕ) : ℝ :=
  (M [((0,0),o),((n,0),o)]).re
end

section
open MeasureTheory

variable {N : ℕ} {V E X : Type} [Fintype E] [TopologicalSpace X] [CompactSpace X]
  [MeasurableSpace X] [BorelSpace X]

def finiteMom (G : Graph V E) (s : Spins N V X) (μ : Measure X) [IsProbabilityMeasure μ]
    (π : Site → V) : Moments N :=
  fun A => expect μ (G.weight s) ((A.map (fun p => s.comp (π p.1) p.2)).prod)
end

section
open MeasureTheory

variable {N : ℕ}

/-- The periodic square of side 2k+4. -/
abbrev Vertex (k : ℕ) := ZMod (2*k+4) × ZMod (2*k+4)

def wrap (k : ℕ) (p : Site) : Vertex k := (p.1,p.2)

/-- Count each horizontal and each vertical edge once. -/
def torus (k : ℕ) (β : ℝ) (hβ : 0 < β) : Graph (Vertex k) (Vertex k × Bool) where
  src := Prod.fst
  dst e := e.1 + if e.2 then (1,0) else (0,1)
  coupling _ := β
  ferro _ := hβ.le
end

section
open scoped InnerProductSpace ComplexConjugate

variable {A E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E]

def perp (e : E) : Submodule ℂ E := (ℂ ∙ e)ᗮ
end

section
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E]

/-- The norm of the operator with domain restricted to a linear subspace. -/
def sectorNorm (T : E →L[ℂ] E) (U : Submodule ℂ E) : ℝ := ‖T.comp U.subtypeL‖
end

section
open scoped InnerProductSpace

abbrev SpinMatrix (N : ℕ) := Matrix (Fin N) (Fin N) ℝ

def Orthogonal {N : ℕ} (g : SpinMatrix N) : Prop :=
  ∀ j k, ∑ i, g i j * g i k = if j = k then 1 else 0

def Rotation {N : ℕ} (g : SpinMatrix N) : Prop := Orthogonal g ∧ g.det = 1

/-- Simultaneous coordinate substitution on every occurrence of a spin.
The order of the list is unchanged. -/
def rotateWord {N : ℕ} {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (g : SpinMatrix N) : Future N → (Future N → H) → H
  | [], v => v []
  | a :: w, v => ∑ j, (g a.2 j : ℂ) • rotateWord g w (fun t => v ((a.1,j) :: t))

/-- The site-reflection realization of §5.2 of the mass-gap law.
The matrix elements use the actual reflected and translated monomials.
Simultaneous rotations act by substitution on all words. -/
structure Transfer {N : ℕ} (M : Moments N) (H : Type)
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] where
  T : H →L[ℂ] H
  e : H
  v : Future N → H
  unit : inner ℂ e e = 1
  empty : v [] = e
  vacuum : T e = e
  symm : ∀ x y, inner ℂ (T x) y = inner ℂ x (T y)
  positive : ∀ x, 0 ≤ (inner ℂ x (T x)).re
  contraction : ‖T‖ ≤ 1
  reflect_form : ∀ w z n, inner ℂ (v w) ((T ^ n) (v z)) = M (reflect w ++ advance n z)
  act : SpinMatrix N → H ≃ₗᵢ[ℂ] H
  commute : ∀ g, Orthogonal g → ∀ x, act g (T x) = T (act g x)
  pullback : ∀ g, Orthogonal g → ∀ w, act g (v w) = rotateWord g w v

namespace Transfer

variable {N : ℕ} {M : Moments N} {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  (P : Transfer M H)

def fixedBy (S : SpinMatrix N → Prop) : Submodule ℂ H where
  carrier := {x | ∀ g, S g → P.act g x = x}
  zero_mem' _ _ := map_zero _
  add_mem' {x y} hx hy g hg := by rw [map_add, hx g hg, hy g hg]
  smul_mem' c x hx g hg := by rw [map_smul, hx g hg]

def fixed := P.fixedBy Rotation

def charged := P.fixedᗮ

def invariant := P.fixed ⊓ perp P.e

def even := P.fixedBy (fun g => g = -1) ⊓ perp P.e

def fullNorm := sectorNorm P.T (perp P.e)

def invNorm := sectorNorm P.T P.invariant

def chargeNorm := sectorNorm P.T P.charged

def evenNorm := sectorNorm P.T P.even

end Transfer
end

section
/-- A square of side n and its interior of depth d. -/
def square (n d : ℕ) : Finset Site :=
  (Ico (d : ℤ) ((n : ℤ) - d)) ×ˢ (Ico (d : ℤ) ((n : ℤ) - d))
end

section
variable {N : ℕ} {M : Moments N} {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

/-- Continuous local observables in the reflection completion of §5.2.
Y represents the compact space of configurations at nonnegative times.
Q takes the reflection class. No polynomial density is required as input. -/
structure Completion (P : Transfer M H) where
  Y : Type
  [top : TopologicalSpace Y]
  [compact : CompactSpace Y]
  [hausdorff : T2Space Y]
  c : ((ℕ × ℤ) × Fin N) → C(Y,ℂ)
  real_coord : ∀ i y, (c i y).im = 0
  separates : ∀ y z : Y, y ≠ z → ∃ i, c i y ≠ c i z
  Q : C(Y,ℂ) →L[ℂ] H
  dense : DenseRange Q
  project : ∀ w, Q ((w.map c).prod) = P.v w

attribute [instance] Completion.top Completion.compact Completion.hausdorff

/-- Goel, mass-gap law, Theorem 1.1, for the orthogonal complement of the
rotation-fixed vectors. This is the joint charged sector. -/
def ChargedGap (P : Transfer M H) : Prop := P.chargeNorm < 1

/-- ExactO4, Proposition 2.3, even transfer norm bound in the periodic plane
state. The endpoint is specified by the spin moment roots as in (2.9). -/
def ExactO4 (P : Transfer M H) (o : Fin N) : Prop :=
  ∀ r : ℝ, Tendsto (fun n : ℕ => (axial M o n) ^ ((n : ℝ)⁻¹)) atTop (𝓝 r) →
    P.evenNorm ≤ r ^ 2

def fullMass (P : Transfer M H) : ℝ := -Real.log P.fullNorm

def invMass (P : Transfer M H) : ℝ := -Real.log P.invNorm

def spinMass (M : Moments N) (o : Fin N) : ℝ :=
  limUnder atTop (fun n : ℕ => -Real.log (axial M o n) / n)

/-- The one-loop rate in the inverse temperature β. -/
def OneLoop (N : ℕ) (m : ℝ → ℝ) : Prop :=
  Tendsto (fun β => -Real.log (m β) / β) atTop (𝓝 (2 * Real.pi / ((N : ℝ) - 2)))

/-- The family statement in the last sentence of Goel's Theorem 1.1. -/
def ChargedLaw (N : ℕ) (q : ℝ → ℝ) : Prop :=
  OneLoop N (fun β => -Real.log (q β))
end

section
open MeasureTheory

variable {N : ℕ} {Y : Type} [TopologicalSpace Y] [MeasurableSpace Y]

/-- Read the spin at each site by evaluating the configuration there. -/
def productSpins (V : Type) (c : Fin N → C(Y,ℝ))
    (hc : ∀ y, ∑ i, c i y ^ 2 = 1) : Spins N V (V → Y) where
  coord v i := ⟨fun x => c i (x v), (c i).continuous.comp (continuous_apply v)⟩
  unit v x := hc (x v)

/-- Independent spins with common law `ν`. -/
abbrev productLaw (V : Type) [Fintype V] (ν : Measure Y) : Measure (V → Y) :=
  Measure.pi (fun _ : V => ν)
end

section
open MeasureTheory

/-- The unit sphere in real Euclidean space with N coordinates. -/
abbrev UnitSpin (N : ℕ) : Type := Metric.sphere (0 : EuclideanSpace ℝ (Fin N)) 1

/-- The coordinate functions of a single spin. -/
def sphereCoord (N : ℕ) : Fin N → C(UnitSpin N, ℝ) :=
  fun i => ⟨fun y => y.val i, (EuclideanSpace.proj i).continuous.comp continuous_subtypeVal⟩

/-- Euclidean surface measure before normalization. -/
abbrev sphereSurface (N : ℕ) : Measure (UnitSpin N) :=
  (volume : Measure (EuclideanSpace ℝ (Fin N))).toSphere

/-- The uniform law on a single spin. -/
def sphereLaw (N : ℕ) : Measure (UnitSpin N) :=
  (sphereSurface N Set.univ)⁻¹ • sphereSurface N
end

section
open MeasureTheory

/-- For N ≠ 0 the uniform reference probability is normalized Euclidean surface measure. -/
instance sphere_probability (N : ℕ) [NeZero N] : IsProbabilityMeasure (sphereLaw N) := by
  have hmass : NeZero (sphereSurface N) := ⟨Measure.toSphere_ne_zero _⟩
  unfold sphereLaw
  infer_instance

/-- One unit vector at each vertex, read in the standard orthonormal basis. -/
def sphereSites (N : ℕ) (V : Type) : Spins N V (V → UnitSpin N) :=
  productSpins V (sphereCoord N) (by
    intro y
    change ∑ i, y.val i ^ 2 = 1
    rw [← EuclideanSpace.real_norm_sq_eq, norm_eq_of_mem_sphere y, one_pow])

variable {N : ℕ} [NeZero N]

/-- Polynomial nonvanishing on the periodic squares with the product of
uniform sphere laws. Each label set used by the polynomial is finite. -/
def RotorSquares (o : Fin N) {β : ℝ} (hβ : 0 < β) : Prop :=
  ∀ k (ι : Type), DAmbrosio ι (torus k β hβ) (sphereSites N (Vertex k))
    (productLaw (Vertex k) (sphereLaw N)) o

/-- Convergence on every cylinder monomial along growing even square tori. -/
def SquareLimit (M : Moments N) {β : ℝ} (hβ : 0 < β) : Prop :=
  ∃ size : ℕ → ℕ, Tendsto size atTop atTop ∧ ∀ A,
    Tendsto (fun n => finiteMom (torus (size n) β hβ) (sphereSites N (Vertex (size n)))
      (productLaw (Vertex (size n)) (sphereLaw N)) (wrap (size n)) A) atTop (𝓝 (M A))
end

section
open MeasureTheory

variable {V Y : Type} [MeasurableSpace Y]

/-- Replace the spins of `x` on `d` by those of `y`. -/
def mix (d : Finset V) [DecidableEq V] (x y : V → Y) : V → Y :=
  fun i => if i ∈ d then y i else x i
end

section
/-- The source and positive coordinate direction specify each nearest-neighbor bond once. -/
abbrev SquareBond := Site × Bool

namespace SquareBond

def step (b : Bool) : Site := if b then (1, 0) else (0, 1)

def target (e : SquareBond) : Site := e.1 + step e.2

def inside (n : ℕ) : Finset SquareBond :=
  (square n 0 ×ˢ (univ : Finset Bool)).filter fun e => target e ∈ square n 0

/-- Union removes the duplicate when both ends lie in d. -/
def incident (d : Finset Site) : Finset SquareBond :=
  let outgoing : Finset SquareBond := d ×ˢ univ
  outgoing ∪ outgoing.image (fun e => (e.1 - step e.2, e.2))

end SquareBond

variable {Y : Type} [TopologicalSpace Y]

def translateConfig (p : Site) : C(Site → Y, Site → Y) :=
  ⟨fun x i => x (p + i), continuous_pi fun i => continuous_apply (p + i)⟩

namespace SquareBond

def value (A : C(Y × Y, ℝ)) (x : Site → Y) (e : SquareBond) : ℝ :=
  A (x e.1, x (target e))

def weight (A : C(Y × Y, ℝ)) (s : Finset SquareBond) : C(Site → Y, ℝ) where
  toFun x := Real.exp (∑ e ∈ s, value A x e)
  continuous_toFun := by
    apply Continuous.rexp
    apply continuous_finsetSum
    intro e _
    exact A.continuous.comp ((continuous_apply e.1).prodMk (continuous_apply (target e)))

end SquareBond

/-- Free boundary weight, with both endpoints of every bond inside the square. -/
def freeWeight (A : C(Y × Y, ℝ)) (n : ℕ) : C(Site → Y, ℝ) :=
  SquareBond.weight A (SquareBond.inside n)

/-- Conditional weight, including all bonds crossing the boundary of d. -/
def localWeight (A : C(Y × Y, ℝ)) (d : Finset Site) : C(Site → Y, ℝ) :=
  SquareBond.weight A (SquareBond.incident d)
end

section
open MeasureTheory

abbrev Config (N : ℕ) := Site → UnitSpin N

variable {N : ℕ} [NeZero N]

/-- Independent uniform spins at every lattice site. -/
def iidSpins (N : ℕ) [NeZero N] : Measure (Config N) :=
  Measure.infinitePi (fun _ : Site => sphereLaw N)

def interaction (N : ℕ) (β : ℝ) : C(UnitSpin N × UnitSpin N, ℝ) :=
  ⟨fun x => β * ∑ i, sphereCoord N i x.1 * sphereCoord N i x.2, by fun_prop⟩

def dotTest (N h : ℕ) : C(Config N,ℝ) :=
  ⟨fun x => ∑ i, sphereCoord N i (x (0,0)) * sphereCoord N i (x (h,0)), by fun_prop⟩

def shiftTest (p : Site) (f : C(Config N,ℝ)) : C(Config N,ℝ) :=
  f.comp (translateConfig p)

/-- The finite-region kernel with the exterior fixed. Its normalizer is the
integral of a strictly positive continuous weight. -/
def GibbsKernel (β : ℝ) (K : Finset Site → C(Config N,ℝ) → C(Config N,ℝ)) : Prop :=
  ∀ d f x, let w := localWeight (interaction N β) d
           K d f x * (∫ y, w (mix d x y) ∂iidSpins N) =
             ∫ y, f (mix d x y) * w (mix d x y) ∂iidSpins N

/-- Stationarity and finite-region resampling, tested on continuous functions. -/
def GibbsState (K : Finset Site → C(Config N,ℝ) → C(Config N,ℝ))
    (μ : ProbabilityMeasure (Config N)) : Prop :=
  (∀ p (f : C(Config N,ℝ)), (∫ x, shiftTest p f x ∂μ) = ∫ x, f x ∂μ) ∧
  (∀ d f, (∫ x, K d f x ∂μ) = ∫ x, f x ∂μ)

/-- The actual law has the indicated cylinder moments. -/
def HasMoments (μ : ProbabilityMeasure (Config N)) (M : Moments N) : Prop :=
  ∀ w, M w = ∫ x : Config N, ((w.map fun p => (sphereCoord N p.2 (x p.1) : ℂ)).prod) ∂μ

/-- Barez, introduction and Theorems 1 and 2. A periodic limit is a stationary
Gibbs law and that law is unique in dimension two. -/
def BarezSquare (β : ℝ) (M : Moments N) : Prop :=
  ∀ K, GibbsKernel (N := N) β K → ∃ μ : ProbabilityMeasure (Config N),
    HasMoments μ M ∧ GibbsState K μ ∧ ∀ ν, GibbsState K ν → μ = ν

/-- ClassicalON, Theorem 1.1, specialized to free squares and pairs along
one axis. Sites outside the square are independent and have no bonds. -/
def FreeDecay (N : ℕ) [NeZero N] (β : ℝ) : Prop :=
  ∃ C q : ℝ, 0 < C ∧ 0 < q ∧ q < 1 ∧ ∀ n h : ℕ,
    ∀ p ∈ square n 0, p + ((h : ℤ), 0) ∈ square n 0 →
      let w := freeWeight (interaction N β) n
      (∫ x, shiftTest p (dotTest N h) x * w x ∂iidSpins N) /
        (∫ x, w x ∂iidSpins N) ≤ C * q ^ h
end

section
open MeasureTheory
open scoped ComplexConjugate

abbrev FutureSpace (N : ℕ) := (ℕ × ℤ) → UnitSpin N

def coordF (N : ℕ) (i : (ℕ × ℤ) × Fin N) : C(FutureSpace N, ℂ) :=
  (sphereSites N (ℕ × ℤ)).comp i.1 i.2

def futurePart (N : ℕ) : C(Config N, FutureSpace N) :=
  ⟨fun x a => x ((a.1 : ℤ),a.2), continuous_pi fun _ => continuous_apply _⟩

def pastPart (N : ℕ) : C(Config N, FutureSpace N) :=
  ⟨fun x a => x (-(a.1 : ℤ),a.2), continuous_pi fun _ => continuous_apply _⟩

def Local {N : ℕ} (f : FutureSpace N → ℂ) : Prop :=
  Measurable f ∧ (∃ B : ℝ, ∀ y, ‖f y‖ ≤ B) ∧
    ∃ S : Finset (ℕ × ℤ), ∀ y z, (∀ p ∈ S, y p = z p) → f y = f z

/-- The bounded local function definition of the reflection space. Only the
restriction of the class map to bounded measurable local functions is specified.
The vectors of individual monomials are the word vectors of the realization. -/
structure LocalCompletion {N : ℕ} {M : Moments N} {H : Type}
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] (P : Transfer M H) where
  μ : ProbabilityMeasure (Config N)
  moments : HasMoments μ M
  q : (FutureSpace N → ℂ) → H
  zero : q 0 = 0
  add : ∀ f g, Local f → Local g → q (f + g) = q f + q g
  smul : ∀ a : ℂ, ∀ f, Local f → q (a • f) = a • q f
  form : ∀ f g, Local f → Local g → inner ℂ (q f) (q g) =
    ∫ x, conj (f (pastPart N x)) * g (futurePart N x) ∂μ
  total : Dense (q '' {f | Local f})
  words : ∀ w : Future N, q ((w.map (coordF N)).prod : C(FutureSpace N,ℂ)) = P.v w
end

section
variable {N : ℕ} [NeZero N] {M : Moments N} {o : Fin N} {β : ℝ}
  {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- Theorem 1.1 at fixed positive inverse temperature for N ≥ 3. Limits from
growing even square tori exist. Each has a probability law. Every law with
these moments admits a transfer realization on the bounded-local reflection
completion, with a dense continuous class map and time acting by translation.
For every such limit and every transfer realization with either completion,
the gap comparison holds for any coordinate, given D'Ambrosio on the tori,
Barez and the finite free-square estimate for N = 3, and the joint charged
gap for N ≥ 4. The norm comparisons are above the vacuum. -/
theorem transfer_gap (hN : 3 ≤ N) (hβ : 0 < β) :
    (∃ m : Moments N, SquareLimit m hβ) ∧
    ∀ m : Moments N, SquareLimit m hβ →
      (∃ μ : MeasureTheory.ProbabilityMeasure (Config N), HasMoments μ m) ∧
      (∀ μ : MeasureTheory.ProbabilityMeasure (Config N), HasMoments μ m →
        ∃ (Y : Type) (_ : NormedAddCommGroup Y) (_ : InnerProductSpace ℂ Y) (_ : CompleteSpace Y)
          (P : Transfer m Y) (B : LocalCompletion P),
          B.μ = μ ∧ Nonempty (Completion P) ∧
          ∀ f, Local f → P.T (B.q f) = B.q (fun x => f (fun p => x (p.1+1,p.2)))) ∧
      ∀ (Y : Type) [NormedAddCommGroup Y] [InnerProductSpace ℂ Y] [CompleteSpace Y]
        (P : Transfer m Y), (Nonempty (Completion P) ∨ Nonempty (LocalCompletion P)) →
        ∀ i : Fin N, RotorSquares i hβ →
        (N = 3 → BarezSquare β m) → (N = 3 → FreeDecay N β) → (4 ≤ N → ChargedGap P) →
        (∀ h : ℕ, 0 < axial m i h) ∧
        Tendsto (fun h : ℕ => -Real.log (axial m i h) / h) atTop (𝓝 (spinMass m i)) ∧
        0 < P.fullNorm ∧ 0 < P.invNorm ∧
        0 < fullMass P ∧ fullMass P = spinMass m i ∧
        spinMass m i ≤ invMass P ∧ invMass P ≤ 2 * spinMass m i := by
  sorry

/-- Theorem 1.1 for fixed N ≥ 4 and a fixed coordinate. Give transfer data
for real β. The periodic limit on growing even square tori, its completion,
D'Ambrosio's input and the charged gap are assumed for β > 0 only.
The joint charged law then implies
the three one-loop laws. The data at β ≤ 0 do not affect the limit. -/
theorem one_loop_sphere {Y : ℝ → Type} [∀ b, NormedAddCommGroup (Y b)]
    [∀ b, InnerProductSpace ℂ (Y b)] [∀ b, CompleteSpace (Y b)]
    (m : ℝ → Moments N) (o : Fin N) (P : ∀ b, Transfer (m b) (Y b))
    (hN : 4 ≤ N) (C : ∀ b, 0 < b → Completion (P b))
    (L : ∀ b, ∀ hb : 0 < b, SquareLimit (m b) hb)
    (hd : ∀ b, ∀ hb : 0 < b, RotorSquares o hb)
    (hg : ∀ b, 0 < b → ChargedGap (P b))
    (hl : ChargedLaw N (fun b => (P b).chargeNorm)) :
    OneLoop N (fun b => fullMass (P b)) ∧ OneLoop N (fun b => spinMass (m b) o) ∧
      OneLoop N (fun b => invMass (P b)) := by
  sorry

/-- Remark 1.2 for four components and positive inverse temperature. In the
unit sphere model on growing even square tori with its limiting reflection realization on a complex Hilbert
space and continuous-observable completion, use D'Ambrosio, the
charged gap and the inversion-even norm estimate of ExactO4. -/
theorem inversion_four (P : Transfer M H) (C : Completion P)
    (hN : N = 4) (hβ : 0 < β) (L : SquareLimit M hβ) (hd : RotorSquares o hβ)
    (h4 : ChargedGap P) (he : ExactO4 P o) :
    invMass P = 2 * spinMass M o := by
  sorry
end

section
open MeasureTheory
variable {N : ℕ} [NeZero N]
variable {V E ι : Type} [Fintype V] [Fintype E] [DecidableEq ι]

/-- Theorem 2.1. Finite graph, nonnegative couplings, independent uniform
reference spins, N ≥ 2, two nonempty disjoint finite sets of labels.
Sites and coordinates can repeat. The distinguished coordinate is arbitrary.
The sole mathematical input is D'Ambrosio's polynomial nonvanishing. -/
theorem finite_sphere (G : Graph V E) (o : Fin N) (x : ι → V) (hN : 2 ≤ N)
    (hd : DAmbrosio ι G (sphereSites N V) (productLaw V (sphereLaw N)) o)
    (a : ι → Fin N) (I J : Finset ι) (hI : I.Nonempty) (hJ : J.Nonempty) (hIJ : Disjoint I J) :
    let s := sphereSites N V
    let μ := productLaw V (sphereLaw N)
    let M := fun S => expect μ (G.weight s) (monomial s x a S)
    let t := (I ×ˢ J).sup' (hI.product hJ)
      (fun p => ‖twoPoint G s μ o (x p.1) (x p.2)‖)
    ‖M (I ∪ J) - M I * M J‖ ≤ 64 ^ (I.card + J.card) *
        ((I.card + J.card).factorial : ℝ) * t := by
  sorry

/-- Lemma 2.2. For N ≥ 2 on a finite ferromagnetic graph with independent
uniform reference spins, D'Ambrosio's polynomial nonvanishing implies real
stability whenever every real field vector is perpendicular to the distinguished
coordinate and has norm at most one. Under the same hypotheses the Rayleigh
inequality holds for distinct
labels a and b outside K at every real assignment on K. -/
theorem sphere_stability (G : Graph V E) (o : Fin N) (x : ι → V) (hN : 2 ≤ N)
    (hd : DAmbrosio ι G (sphereSites N V) (productLaw V (sphereLaw N)) o)
    (v : ι → Fin N → ℝ) (hv : ∀ i, v i o = 0) (hb : ∀ i, ∑ a, v i a ^ 2 ≤ 1) :
    let m := moment G (sphereSites N V) (productLaw V (sphereLaw N)) o x v
    let f := fun S => (m S).re
    (∀ S, (m S).im = 0) ∧
    (∀ L : Finset ι, ∀ z : ι → ℂ, (∀ i ∈ L, 0 < (z i).im) → poly L m z ≠ 0) ∧
    (∀ (K : Finset ι) (a b : ι), a ∉ K → b ∉ K → a ≠ b → ∀ z,
       evalSub K f z * evalSub K (fun S => f (insert a (insert b S))) z ≤
         evalSub K (fun S => f (insert a S)) z * evalSub K (fun S => f (insert b S)) z) := by
  sorry
end

end Spin
