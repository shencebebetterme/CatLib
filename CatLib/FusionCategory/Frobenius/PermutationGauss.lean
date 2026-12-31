/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-31 16:03:44 +08:00
-/
module

public import CatLib.FusionCategory.Frobenius.ConnectedReduction

/-! # Stability of the vertical valuation under coordinate permutations -/

@[expose] public section
noncomputable section
namespace CatLib.Frobenius.External.Companion.Specialization
open Function Set
open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 700000
namespace Mixed

open Arrangement MvPolynomial
variable {J k N G : Type} [Field k] [Field N] [Algebra k N] [Group G]
    {V : ValuationSubring k} {W : ValuationSubring N} {z : J → N} {ρ : G →* RingAut N}
variable {b : MvPolynomial J V} {D : Subring N} {x : N}

open IsLocalRing

theorem Gauss.perm (g : Gauss V W z) (s : Equiv.Perm J) : Gauss V W (z ∘ s) := by
  have h (i) : (z ∘ s) i ∈ W := g.vars (s i)
  let _ := g.above.embed.toAlgebra
  exact (g.above.gauss_iff h).mpr (((g.above.gauss_iff g.vars).mp g).comp s s.injective)

theorem Gauss.move {H : Type} [Group H] {φ : H →* RingAut N}
    (g : Gauss V W z) (c : ∀ a : k, algebraMap k N a ∈ invariants φ)
    (h : H) (v : Gauss V W (φ h ∘ z)) (m : x ∈ fixedField k z) (e : x ∈ W) :
    φ h x ∈ W := by
  obtain ⟨u,d,n,t⟩ := g.fraction m e
  have a : W.valuation (atVars V (φ h ∘ z) d) = 1 :=
    v.norm_one (fun u => n.not_lt ((g.small _).mpr u))
  have r := congrArg (φ h) t
  rw [map_mul,act_vars c,act_vars c] at r
  have b := (W.valuation_le_one_iff _).mpr (v.integral u)
  rwa [← r,map_mul,a,mul_one,W.valuation_le_one_iff] at b

theorem stable_extended [Finite G] {H : Type} [Group H] {φ : H →* RingAut N}
    (gal : Over ρ (fixedField k z)) (g : Gauss V W z) (w : Stable ρ W.toSubring)
    (c : ∀ a : k, algebraMap k N a ∈ invariants φ)
    (e : ∀ h, ∃ s : Equiv.Perm J, φ h ∘ z = z ∘ s) : Stable φ W.toSubring := by
  let D := W.toSubring ⊓ invariants ρ
  have : Finite w.action.range := Finite.of_surjective _ w.action.rangeRestrict_surjective
  intro h x m
  have i : x ∈ integralRing D := w.integral inf_le_left rfl m
  let U := W.comap (φ h).toRingHom
  have a : D ≤ U.toSubring := by
    intro r b
    obtain ⟨s,eq⟩ := e h
    exact g.move c h (by rw [eq]; exact g.perm s) ((gal.fixed r).mp b.2) b.1
  exact int_le a i

end Mixed

end CatLib.Frobenius.External.Companion.Specialization
