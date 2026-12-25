/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-25 08:14:37 +08:00
-/
module

public import CatLib.CategoryTheory.Homological.Bar.HochschildExt
public import CatLib.CategoryTheory.Homological.Bar.EnvelopePresentation
public import CatLib.CategoryTheory.Homological.Relative.AbsoluteBoundary

/-! # The precise low-degree comparison for any algebra

There is an isomorphism in degrees zero and one, and an injection
in degree two with an explicit image criterion. It can be a proper
injection, as in `HochschildCounterexample`.
-/

@[expose] public section
noncomputable section
namespace CatLib.Enveloping
open CategoryTheory Category Limits
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000

open scoped TensorProduct ModuleCat.Algebra
universe u
open AugmentedHochschild MonoidalCategory
open InternalHochschild
variable (k A : Type u) [CommRing k] [Ring A] [Algebra k A]
local notation "R" => A ⊗[k] Aᵐᵒᵖ
local notation "U" => ScalarExtension.ground k (R)
local notation "a₀" => algebraObject k A
local notation "c₀" => ScalarExtension.adjunction k (R)


open Abelian
attribute [local instance] ScalarExtension.preservesEpis
variable (M : ModuleCat.{u} (A ⊗[k] Aᵐᵒᵖ))
local notation "res" => Bar.resolution (c₀) (regular k A)

/-- Forget the ground-ring splittings of the extensions. -/
def comparison (n : ℕ) :
    (hochschild k A M).homology n →ₗ[k] Ext.{u} (regular k A) M n :=
  ((res).absolute k M n).comp (relativeEquiv k A M n).toLinearMap

def zeroEquiv : (hochschild k A M).homology 0 ≃ₗ[k] Ext.{u} (regular k A) M 0 :=
  LinearEquiv.ofBijective (comparison k A M 0)
    (((res).absolute_zero_bijective k M).comp (relativeEquiv k A M 0).bijective)

/-- The comparison in degree one requires no ground-ring projectivity. -/
def oneEquiv : (hochschild k A M).homology 1 ≃ₗ[k] Ext.{u} (regular k A) M 1 :=
  letI := free_projective k A
  LinearEquiv.ofBijective (comparison k A M 1)
    (((res).absolute_one_bijective k M (multiply k A) (split_multiply k A)).comp
      (relativeEquiv k A M 1).bijective)

theorem two_injective : Function.Injective (comparison k A M 2) := by
  let := free_projective k A
  exact ((presentation k A).absolute_two_injective (c₀) k).comp (relativeEquiv k A M 2).injective

theorem two_mem_iff {S : ModuleCat.{u} (A ⊗[k] Aᵐᵒᵖ)}
    {i : M ⟶ S} {p : S ⟶ kernel (multiply k A)} {e : i ≫ p = 0}
    (h : (ShortComplex.mk i p e).ShortExact) :
    (presentation k A).exact.extClass.comp h.extClass rfl ∈ LinearMap.range (comparison k A M 2) ↔
      IsSplitEpi ((U).map p) := by
  let := free_projective k A
  rw [comparison, LinearMap.range_comp, LinearEquiv.range, Submodule.map_top]
  exact (presentation k A).absolute_two_mem_iff (c₀) k h

/-- The all-degree isomorphism over a projective algebra is the same comparison. -/
theorem ordinaryEquiv_apply [Module.Projective k A] (n : ℕ) (x : (hochschild k A M).homology n) :
    ordinaryEquiv k A M n x = comparison k A M n x := rfl

end CatLib.Enveloping
