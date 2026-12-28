-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Mathlib.Logic.Equiv.Bool
public import Spin.Plane
public import Spin.Torus
@[expose] public section
noncomputable section
open Filter Topology Finset
namespace Spin

open MeasureTheory
variable {N k : ℕ} {o : Fin N} {β : ℝ}

-- An edge is indexed by its source and direction. Only its destination
-- needs to be checked, since the coupling is constant.
theorem torus_weight_permute (B : Box N k o) (hβ : 0 < β)
    (σ : Equiv.Perm (Vertex k)) (τ : Equiv.Perm Bool)
    (hdst : ∀ v b, σ ((torus k β hβ).dst (v,b)) = (torus k β hβ).dst (σ v,τ b))
    (F : B.X → B.X)
    (hF : ∀ v i x, B.spins.coord v i (F x) = B.spins.coord (σ v) i x) (x : B.X) :
    (torus k β hβ).weight B.spins (F x) = (torus k β hβ).weight B.spins x := by
  change Real.exp _ = Real.exp _
  congr 1
  refine Eq.trans ?_ (Equiv.sum_comp (σ.prodCongr τ)
    (fun e => (torus k β hβ).bond B.spins e x))
  refine sum_congr rfl ?_
  rintro ⟨v,b⟩ _
  change (β • B.spins.dot v ((torus k β hβ).dst (v,b))) (F x) =
    (β • B.spins.dot (σ v) ((torus k β hβ).dst (σ v,τ b))) x
  simp only [Spins.dot, smul_apply, sum_apply, mul_apply, hF, hdst]

-- Apply reference-law invariance to the continuous weighted product.
-- This requires no continuity assumption on the change of variables F.
private theorem box_reindex (B : Box N k o) (hβ : 0 < β)
    (σ : Equiv.Perm (Vertex k)) (τ : Equiv.Perm Bool)
    (hdst : ∀ v b, σ ((torus k β hβ).dst (v,b)) = (torus k β hβ).dst (σ v,τ b))
    (ρ : Site → Site) (hρ : ∀ p, wrap k (ρ p) = σ (wrap k p)) (p q : Site) :
    B.mom hβ [(ρ p,o),(ρ q,o)] = B.mom hβ [(p,o),(q,o)] := by
  obtain ⟨F, hF, hinv⟩ := B.permute σ
  let w := (torus k β hβ).weight B.spins
  let f (u v : Site) := B.spins.comp (wrap k u) o * B.spins.comp (wrap k v) o
  have hw : ∀ x, w (F x) = w x := torus_weight_permute B hβ σ τ hdst F hF
  have hf (x : B.X) : f p q (F x) = f (ρ p) (ρ q) x := by
    simp only [f, mul_apply, Spins.comp_apply, hF, hρ]
  have h := hinv ⟨fun x => (w x : ℂ) * f p q x, by fun_prop⟩
  change (∫ x, (w (F x) : ℂ) * f p q (F x) ∂B.μ) = raw B.μ w (f p q) at h
  simp only [hw, hf] at h
  simp only [Box.mom, finiteMom, List.map_cons, List.map_nil, List.prod_cons,
    List.prod_nil, mul_one]
  exact congrArg (fun z : ℂ => (raw B.μ w 1)⁻¹ * z) h

theorem box_shift (B : Box N k o) (hβ : 0 < β) (p q u : Site) :
    B.mom hβ [(p+u,o),(q+u,o)] = B.mom hβ [(p,o),(q,o)] := by
  refine box_reindex B hβ (Equiv.addRight (wrap k u)) (Equiv.refl Bool) ?_ (· + u) ?_ p q
  · intro v b
    exact add_right_comm v (if b then (1,0) else (0,1)) (wrap k u)
  · intro v
    change wrap k (v + u) = wrap k v + wrap k u
    apply Prod.ext <;> simp [wrap]

theorem box_swap (B : Box N k o) (hβ : 0 < β) (p q : Site) :
    B.mom hβ [(p.swap,o),(q.swap,o)] = B.mom hβ [(p,o),(q,o)] := by
  refine box_reindex B hβ (Equiv.prodComm _ _) Equiv.boolNot ?_ Prod.swap (fun _ => rfl) p q
  intro v b
  cases b <;> rfl

end Spin
