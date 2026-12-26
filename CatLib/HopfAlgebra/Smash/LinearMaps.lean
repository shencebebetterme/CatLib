/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-25 07:34:34 +08:00
-/
module
public import CatLib.HopfAlgebra.FiniteModuleRep.FiniteRigid

public import CatLib.HopfAlgebra.Smash.Equivalence
public import CatLib.HopfAlgebra.FiniteModuleRep.TensorCategory
public import CatLib.TensorCategory.Exterior.LinearHom
public import CatLib.TensorCategory.Exterior.ActionExact
public import CatLib.HopfAlgebra.QuantumDouble.RegularTensor

/-! # The space of B-linear maps as morphisms out of the free tensor factor
-/

@[expose] public section
noncomputable section
namespace CatLib.SmashProductPresentation
open CategoryTheory Category Limits MonoidalCategory
open scoped TensorProduct
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000

universe u
variable {k H : Type u} [Field k] [Ring H] [HopfAlgebra k H] [FiniteDimensional k H]
open FiniteModuleRep MonObj
open scoped ModuleCat
local notation "C" => FiniteModuleRep k H

open LeftActionModules LeftActionModules.Braided
open scoped MonoidalLeftAction MonoidalRightAction
attribute [local instance] CatLib.FiniteModuleRep.finiteRigid

open QuantumDouble
attribute [local instance] LeftActionModules.rightAction
variable {B : FiniteModuleRep k H} [MonObj B]
  (M N : LeftActionModules (FiniteModuleRep k H) B)
local notation "L" => regular k H
local notation "E" => tensorRegularHomEquiv k H M.A N.A
local notation "X" => M.A.V
local notation "Y" => N.A.V

/-- Linear maps commuting with the internal algebra, with no equivariance
condition for the Hopf algebra. -/
def intertwiners : Submodule k (X →ₗ[k] Y) where
  carrier := {g | ∀ (b : B.V) (x : X), g (act M b x) = act N b (g x)}
  zero_mem' := by simp
  add_mem' := by
    intro f g hf hg b x
    rw [LinearMap.add_apply, LinearMap.add_apply, hf, hg, map_add]
  smul_mem' := by
    intro c f hf b x
    rw [LinearMap.smul_apply, LinearMap.smul_apply, hf, map_smul]

theorem mem_intertwiners_iff (f : M.A ⊗ (L) ⟶ N.A) :
    (E) f ∈ intertwiners M N ↔ B ◁ f ≫ N.a =
      ((α_ B M.A (L)).inv ≫ M.a ▷ (L)) ≫ f := by
  constructor
  · intro h
    apply (cancel_epi (α_ B M.A (L)).hom).mp
    apply eq_of_tensorRegular k H (B ⊗ M.A) N.A
    intro z
    change B.V ⊗[k] X at z
    induction z with
    | add a b ha hb => rw [TensorProduct.add_tmul, map_add, map_add, ha, hb]
    | tmul a x =>
      have eq := h a x
      rw [tensorRegularHomEquiv_apply, tensorRegularHomEquiv_apply] at eq
      exact eq.symm
  · intro e b x
    rw [tensorRegularHomEquiv_apply, tensorRegularHomEquiv_apply]
    exact congrArg (fun z => z.hom.hom (b ⊗ₜ[k] (x ⊗ₜ[k] (1 : H)))) e.symm

abbrev regularMap (f : M ⊙ᵣ (L) ⟶ N) : M.A ⊗ (L) ⟶ N.A := f.f

theorem regularMap_mem (f : M ⊙ᵣ (L) ⟶ N) :
    (E) (regularMap M N f) ∈ intertwiners M N :=
  (mem_intertwiners_iff M N _).mpr f.h

def freeLinear : (M ⊙ᵣ (L) ⟶ N) →ₗ[k] (X →ₗ[k] Y) where
  toFun f := (E) (regularMap M N f)
  map_add' f g := map_add (E) (regularMap M N f) (regularMap M N g)
  map_smul' a f := map_smul (E) a (regularMap M N f)

/-- Evaluation at the regular generator identifies the whole space of
linear intertwiners for the underlying algebra. -/
def freeIntertwiners : (M ⊙ᵣ (L) ⟶ N) ≃ₗ[k] intertwiners M N := by
  refine LinearEquiv.ofBijective ((freeLinear M N).codRestrict _ (regularMap_mem M N)) ⟨?_, ?_⟩
  · intro f g e
    have h : (E) (regularMap M N f) = (E) (regularMap M N g) := congrArg (fun x : intertwiners M N => x.val) e
    exact Monad.Algebra.Hom.ext ((E).injective h)
  · rintro ⟨f, hf⟩
    have h := (mem_intertwiners_iff M N ((E).symm f)).mp (by rwa [LinearEquiv.apply_symm_apply])
    exact ⟨⟨(E).symm f, h⟩, Subtype.ext ((E).apply_symm_apply f)⟩

theorem freeIntertwiners_apply (f : M ⊙ᵣ (L) ⟶ N) (x : X) :
    ((freeIntertwiners M N f).val x) = (regularMap M N f).hom.hom (x ⊗ₜ[k] (1 : H)) :=
  tensorRegularHomEquiv_apply k H M.A N.A (regularMap M N f) x

end CatLib.SmashProductPresentation
