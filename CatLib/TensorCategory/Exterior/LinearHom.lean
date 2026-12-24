/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-25 03:52:20 +08:00
-/
module

public import CatLib.TensorCategory.Exterior.InternalModules
public import CatLib.TensorCategory.Module.RelativeDeligneAlgebra
import Mathlib.Tactic.CategoryTheory.Monoidal.Basic

/-! # Linearity of the comparison on exterior morphisms
-/

@[expose] public section
noncomputable section
namespace CatLib
open CategoryTheory Category Limits MonoidalCategory MonoidalLeftAction
open scoped MonoidalLeftAction MonoidalRightAction
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000
variable {C N : Type*} [Category* C] [Category* N] [MonoidalCategory C]
  [MonoidalLeftAction C N]
namespace LeftActionModules
attribute [local instance] rightAction
variable {A : C} [MonObj A] {m n : N} {H : C}
  {L L' K K' : LeftActionModules C A}
variable (k : Type*) [Field k] [Abelian C] [Abelian N] [Linear k C] [Linear k N]
  [MonoidalPreadditive C] [MonoidalLinear k C] [RigidCategory C]
  [(actionLeft N A).Additive] [(actionLeft N A).Linear k] [PreservesFiniteColimits (actionLeft N A)]
  [(actionRight C m).Linear k] [PreservesFiniteLimits (actionRight C m)]
  [PreservesFiniteColimits (actionRight C m)]

variable (h : ModuleInternalHom C m n H)

def orbitLinearEquiv (X Y : C) :
    (X ⊙ₗ m ⟶ Y ⊙ₗ n) ≃ₗ[k] (X ⟶ Y ⊗ H) :=
  let := Functor.additive_of_preserves_binary_products (actionRight C m)
  LinearEquiv.symm
    { toEquiv := (h.orbitEquiv X Y).symm
      map_add' := fun f g => by
        simp only [Equiv.toFun_as_coe, ModuleInternalHom.orbitEquiv_symm]
        rw [show (f+g) ⊵ₗ m = f ⊵ₗ m + g ⊵ₗ m from (actionRight C m).map_add (f := f) (g := g),
          Preadditive.add_comp]
      map_smul' := fun r f => by
        simp only [Equiv.toFun_as_coe, ModuleInternalHom.orbitEquiv_symm]
        rw [show (r • f) ⊵ₗ m = r • f ⊵ₗ m from (actionRight C m).map_smul r f,
          Linear.smul_comp, RingHom.id_apply] }

def exteriorLinearEquiv (L K : LeftActionModules C A) :
    ((exteriorAt A m).obj L ⟶ (exteriorAt A n).obj K) ≃ₗ[k] (L ⟶ K ⊙ᵣ H) where
  toEquiv := exteriorEquiv h L K
  map_add' f g := Monad.Algebra.Hom.ext (map_add (orbitLinearEquiv k h L.A K.A) f.f g.f)
  map_smul' r f := Monad.Algebra.Hom.ext (map_smul (orbitLinearEquiv k h L.A K.A) r f.f)

end LeftActionModules

end CatLib
