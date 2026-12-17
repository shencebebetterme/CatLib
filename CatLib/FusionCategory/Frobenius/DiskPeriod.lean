/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-14 10:15:41 +08:00
-/
module

public import CatLib.FusionCategory.Frobenius.DiskSystem
public import CatLib.FusionCategory.Frobenius.NaturalPeriod

/-! # Descent of four-point periods through the attached disks

The input concerning a slice is a realization of each internal disk
motion by an element commuting with the central variable. The period
then descends uniquely through the actual product of quotient maps.
-/

@[expose] public section
noncomputable section
namespace CatLib.Frobenius.Disk
open CategoryTheory MonoidalCategory Limits Semisimple ColoredBraid
open scoped Classical
attribute [local instance] Abelian.hasFiniteBiproducts
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 750000

variable {C : Type*} [Category* C] [FusionCategory ℂ C]

open Sphere.Four Boundary groupCohomology

namespace System

variable {G V : Type} [Group G] [AddCommGroup V] [Module ℂ V]
    (D : System C) (ρ : Representation ℂ G V) {r : ℕ} (f : Sphere.Ordered r 4 →* G)
    (e : V ≃ₗ[ℂ] (𝟙_ C ⟶ D.source))

/-- Internal motions and the central sphere act on disjoint parts. -/
def Internal : Prop :=
  ∀ s ∈ D.motions, ∃ a : G, (∀ g, Commute a (f g)) ∧ ∀ v, e (ρ a v) = e v ≫ s

variable (N : Normalization (pull (Rep.of ρ.dual) f)) (hr : 0 < r)
    (b : cocycles₁ (Rep.of ρ.dual))

include hr in
theorem descent (hi : D.Internal ρ f e) :
    ∃! η : Module.Dual ℂ (𝟙_ C ⟶ D.target),
      ∀ v, η (e v ≫ D.quotient) = N.period (restrict b f) v := by
  let ξ : Module.Dual ℂ V := N.period (restrict b f)
  have h (s) (hs : s ∈ D.motions) (u : 𝟙_ C ⟶ D.source) :
      ξ (e.symm (u ≫ s)) = ξ (e.symm u) := by
    obtain ⟨a,ha,he⟩ := hi s hs
    have inv : ρ.dual a⁻¹ ξ = ξ :=
      N.centralizer f hr b a⁻¹ fun g => (ha g).inv_left
    have act (v : V) : ξ (ρ a v) = ξ v := by
      have ht : ξ (ρ a⁻¹⁻¹ v) = ξ v := DFunLike.congr_fun inv v
      rwa [inv_inv] at ht
    obtain ⟨v,rfl⟩ := e.surjective u
    rw [← he,e.symm_apply_apply,e.symm_apply_apply,act]
  let := FusionCategory.simpleUnit (C := C) ℂ
  obtain ⟨η,hη,unique⟩ := D.descend_covector (𝟙_ C) (ξ.comp e.symm.toLinearMap) h
  refine ⟨η,fun v => ?_,?_⟩
  · change _ = ξ v
    rw [hη,LinearMap.comp_apply,LinearEquiv.coe_coe,e.symm_apply_apply]
  · intro z hz
    apply unique
    intro v
    obtain ⟨w,rfl⟩ := e.surjective v
    rw [hz,LinearMap.comp_apply,LinearEquiv.coe_coe,e.symm_apply_apply]

/-- A quotient column with an invariant lift has zero period. -/
theorem constant_column (ss : (pull (Rep.of ρ.dual) f).ρ.IsSemisimpleRepresentation)
    (η : Module.Dual ℂ (𝟙_ C ⟶ D.target))
    (hη : ∀ v, η (e v ≫ D.quotient) = N.period (restrict b f) v)
    (v : V) (hv : ∀ g, ρ (f g) v = v) : η (e v ≫ D.quotient) = 0 := by
  rw [hη]
  let ℓ : Module.Dual ℂ V →ₗ[ℂ] ℂ := Module.Dual.eval ℂ V v
  refine N.constant ss ℓ ?_ (restrict b f)
  intro g x
  change x (ρ (f g)⁻¹ v) = x v
  rw [← map_inv,hv]

end System

end CatLib.Frobenius.Disk
