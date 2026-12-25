/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-25 11:34:35 +08:00
-/
module

public import CatLib.CategoryTheory.Linear.ModuleObjects.BaseChange

/-! # The underlying action of the tensor product algebra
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

variable (k K) (F : C ⥤ D) [F.Additive] [F.Linear k]

/-- Forget linearity over K after applying the induced functor. -/
abbrev underlying := lift k K F ⋙ forget k K D

/-- All coefficients act on the underlying functor. -/
def actionMap : K →ₐ[k] End (underlying k K F) where
  toFun a := .of {
    app X := (((lift k K F).obj X).ρ a).asHom
    naturality _ _ f := (comm ((lift k K F).map f) a).symm }
  map_one' := End.ext (NatTrans.ext (funext fun X =>
    congrArg End.asHom (map_one ((lift k K F).obj X).ρ)))
  map_zero' := End.ext (NatTrans.ext (funext fun X =>
    congrArg End.asHom (map_zero ((lift k K F).obj X).ρ)))
  map_mul' a b := End.ext (NatTrans.ext (funext fun X =>
    congrArg End.asHom (map_mul ((lift k K F).obj X).ρ a b)))
  map_add' a b := End.ext (NatTrans.ext (funext fun X =>
    congrArg End.asHom (map_add ((lift k K F).obj X).ρ a b)))
  commutes' r := End.ext (NatTrans.ext (funext fun X =>
    congrArg End.asHom (((lift k K F).obj X).ρ.commutes r)))

/-- Evaluate a natural transformation after forgetting the action. -/
def precompose : End F →ₐ[k] End (underlying k K F) where
  toFun s := .of (CategoryTheory.Functor.whiskerLeft (forget k K C) s.asHom)
  map_one' := rfl
  map_zero' := rfl
  map_mul' _ _ := rfl
  map_add' _ _ := rfl
  commutes' _ := rfl

/-- Multiplication by any coefficient followed by a natural endomorphism. -/
def representation : K ⊗[k] End F →ₐ[k] End (underlying k K F) :=
  Algebra.TensorProduct.lift (actionMap k K F) (precompose k K F) (fun a s =>
    End.ext (NatTrans.ext (funext fun X => (s.asHom.naturality (X.ρ a).asHom).symm)))

/-- The underlying transformation. -/
def restrict : End (lift k K F) →ₐ[k] End (underlying k K F) where
  toFun s := .of (CategoryTheory.Functor.whiskerRight s.asHom (forget k K D))
  map_one' := rfl
  map_zero' := rfl
  map_mul' _ _ := rfl
  map_add' _ _ := rfl
  commutes' _ := rfl

theorem restrict_injective : Function.Injective (restrict k K F) :=
  fun _ _ e => End.ext (NatTrans.ext (funext fun X =>
    ext (NatTrans.congr_app (congrArg End.asHom e) X)))

variable {k K F}

theorem representation_tmul (a : K) (s : End F) (X : ModuleObjects k K C) :
    (representation k K F (a ⊗ₜ[k] s)).asHom.app X = s.asHom.app X.obj ≫ F.map (X.ρ a).asHom :=
  rfl

theorem restrict_app (s : End (lift k K F)) (X : ModuleObjects k K C) :
    (restrict k K F s).asHom.app X = hom (s.asHom.app X) := rfl

end CatLib.ModuleObjects
