/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-25 11:24:40 +08:00
-/
module

public import CatLib.CategoryTheory.Linear.ModuleObjects.Central
public import Mathlib.RingTheory.TensorProduct.Maps

/-! # The central base scalarChange homomorphism
-/

@[expose] public section
noncomputable section
namespace CatLib.ModuleObjects
open CategoryTheory Category Limits
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000

universe u v w
variable {k K : Type*} [CommRing k] [Ring K] [Algebra k K]
  {C D : Type*} [Category* C] [Category* D] [Preadditive C] [Preadditive D]
  [Linear k C] [Linear k D]

open scoped TensorProduct
section

variable (k K) (F : C ⥤ D) [F.Additive] [F.Linear k]

/-- The map of Proposition 3 in degree one. -/
def baseChange : Subalgebra.center k K ⊗[k] End F →ₐ[k] End (lift k K F) :=
  Algebra.TensorProduct.lift (scalars k K F) (extend k K F) (fun a _ => scalar_commute _ a _)

variable {k K}

theorem baseChange_tmul (a : Subalgebra.center k K) (s : End F) :
    baseChange k K F (a ⊗ₜ[k] s) = scalars k K F a * extend k K F s := rfl

theorem baseChange_app (a : Subalgebra.center k K) (s : End F) (X : ModuleObjects k K C) :
    hom ((baseChange k K F (a ⊗ₜ[k] s)).asHom.app X) =
      s.asHom.app X.obj ≫ F.map (X.ρ a.val).asHom := rfl

end

section Commutative
variable {L : Type*} [CommRing L] [Algebra k L] (F : C ⥤ D) [F.Additive] [F.Linear k]

variable (k L)

/-- For commutative coefficients the entire ring acts. -/
def center : L ≃ₐ[k] Subalgebra.center k L where
  toFun a := ⟨a, Subalgebra.mem_center_iff.mpr (fun b => mul_comm b a)⟩
  invFun := Subtype.val
  left_inv _ := rfl
  right_inv _ := rfl
  map_mul' _ _ := rfl
  map_add' _ _ := rfl
  commutes' _ := rfl

def tensorCenter : L ⊗[k] End F ≃ₐ[k] Subalgebra.center k L ⊗[k] End F :=
  Algebra.TensorProduct.congr (center k L) (AlgEquiv.refl : End F ≃ₐ[k] End F)

/-- Base change for commutative coefficients. -/
def scalarChange : L ⊗[k] End F →ₐ[k] End (lift k L F) :=
  (baseChange k L F).comp (tensorCenter k L F).toAlgHom

theorem baseChange_bijective_iff :
    Function.Bijective (baseChange k L F) ↔ Function.Bijective (scalarChange k L F) :=
  ((tensorCenter k L F).bijective.of_comp_iff (baseChange k L F)).symm

variable {k L}

theorem scalarChange_app (a : L) (s : End F) (X : ModuleObjects k L C) :
    hom ((scalarChange k L F (a ⊗ₜ[k] s)).asHom.app X) =
      s.asHom.app X.obj ≫ F.map (X.ρ a).asHom := rfl

end Commutative

end CatLib.ModuleObjects
