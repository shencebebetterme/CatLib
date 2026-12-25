/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-25 11:24:20 +08:00
-/
module

public import CatLib.CategoryTheory.Linear.ModuleObjects.Lift
public import Mathlib.Algebra.Algebra.Subalgebra.Basic

/-! # Central coefficients and natural transformations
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

variable (k K) (F : C ⥤ D) [F.Additive] [F.Linear k]

/-- Extend a natural transformation by retaining the same components. -/
def extend : End F →ₐ[k] End (lift k K F) where
  toFun s := .of {
    app X := ⟨s.asHom.app X.obj, fun a => s.asHom.naturality (X.ρ a).asHom⟩
    naturality _ _ f := ext (s.asHom.naturality (hom f)) }
  map_zero' := rfl
  map_one' := rfl
  map_mul' _ _ := rfl
  map_add' _ _ := rfl
  commutes' r := by
    rw [Algebra.algebraMap_eq_smul_one, Algebra.algebraMap_eq_smul_one]
    rfl

variable {k K}

@[simp] theorem extend_app (s : End F) (X : ModuleObjects k K C) :
    hom ((extend k K F s).asHom.app X) = s.asHom.app X.obj := rfl

/-- The action of a central element is equivariant. -/
def scalar (X : ModuleObjects k K D) (a : Subalgebra.center k K) : X ⟶ X :=
  ⟨(X.ρ a.val).asHom, fun b => congrArg End.asHom (show X.ρ a.val * X.ρ b = X.ρ b * X.ρ a.val by
    rw [← map_mul, ← map_mul, (Subalgebra.mem_center_iff.mp a.property b)])⟩

variable (k K)

/-- Central coefficients act naturally on the induced functor. -/
def scalars : Subalgebra.center k K →ₐ[k] End (lift k K F) where
  toFun a := .of {
    app X := scalar ((lift k K F).obj X) a
    naturality _ _ f := ext (comm ((lift k K F).map f) a.val).symm }
  map_zero' := End.ext (NatTrans.ext (funext fun X => ext
    (congrArg End.asHom (map_zero ((lift k K F).obj X).ρ))))
  map_one' := End.ext (NatTrans.ext (funext fun X => ext
    (congrArg End.asHom (map_one ((lift k K F).obj X).ρ))))
  map_mul' a b := End.ext (NatTrans.ext (funext fun X => ext
    (congrArg End.asHom (map_mul ((lift k K F).obj X).ρ a.val b.val))))
  map_add' a b := End.ext (NatTrans.ext (funext fun X => ext
    (congrArg End.asHom (map_add ((lift k K F).obj X).ρ a.val b.val))))
  commutes' r := by
    apply End.ext
    apply NatTrans.ext
    funext X
    apply ext
    exact congrArg End.asHom (((lift k K F).obj X).ρ.commutes r)

variable {k K}

@[simp] theorem scalars_app (a : Subalgebra.center k K) (X : ModuleObjects k K C) :
    hom ((scalars k K F a).asHom.app X) = F.map (X.ρ a.val).asHom := rfl

theorem scalar_commute (a : Subalgebra.center k K) (s : End (lift k K F)) :
    Commute (scalars k K F a) s :=
  End.ext (NatTrans.ext (funext fun X => ext (comm (s.asHom.app X) a.val).symm))

end CatLib.ModuleObjects
