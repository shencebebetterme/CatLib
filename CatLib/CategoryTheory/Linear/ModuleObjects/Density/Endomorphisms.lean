/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-25 12:28:11 +08:00
-/
module

public import CatLib.CategoryTheory.Linear.ModuleObjects.Density.Expansion


/-! # Scalar extension after an arbitrary diagram
-/

@[expose] public section
noncomputable section
namespace CatLib.ModuleObjects.Density
open CategoryTheory Category Limits CatLib.ModuleObjects.Balanced
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000

universe u v w
variable {k K : Type*} [CommRing k] [CommRing K] [Algebra k K]
  {C : Type*} [Category* C] [Preadditive C] [Linear k C]
  [HasFiniteBiproducts C] [HasCokernels C]
  [Module.Finite k K] [Module.Projective k K]
  {J : Type*} [Category* J]
open scoped TensorProduct
open CategoryTheory.Functor

/-- The scalar action on any diagram in the category of module objects. -/
def action (S : J ⥤ ModuleObjects k K C) : K →ₐ[k] End S where
  toFun a := .of {
    app X := mul (S.obj X) a
    naturality _ _ f := (mul_commutes (S.map f) a).symm }
  map_zero' := End.ext (NatTrans.ext (funext fun X => ext
    (congrArg End.asHom (map_zero (S.obj X).ρ))))
  map_one' := End.ext (NatTrans.ext (funext fun X => ext
    (congrArg End.asHom (map_one (S.obj X).ρ))))
  map_mul' a b := End.ext (NatTrans.ext (funext fun X => ext
    (congrArg End.asHom (map_mul (S.obj X).ρ a b))))
  map_add' a b := End.ext (NatTrans.ext (funext fun X => ext
    (congrArg End.asHom (map_add (S.obj X).ρ a b))))
  commutes' r := End.ext (NatTrans.ext (funext fun X => ext
    (congrArg End.asHom ((S.obj X).ρ.commutes r))))

omit [HasFiniteBiproducts C] [HasCokernels C] [Module.Finite k K] [Module.Projective k K] in
theorem action_commutes (S : J ⥤ ModuleObjects k K C) (a : K) (s : End S) :
    Commute (action S a) s :=
  End.ext (NatTrans.ext (funext fun X => (mul_commutes (s.asHom.app X) a).symm))

variable (k K) (T : J ⥤ C)

/-- Apply the free module functor after the diagram. -/
def post : End T →ₐ[k] End (T ⋙ extension k K C) where
  toFun s := End.of (whiskerRight s.asHom (extension k K C))
  map_zero' := End.ext (NatTrans.ext (funext fun _ => (extension k K C).map_zero _ _))
  map_one' := End.ext (NatTrans.ext (funext fun _ => (extension k K C).map_id _))
  map_mul' _ _ := End.ext (NatTrans.ext (funext fun _ => (extension k K C).map_comp _ _))
  map_add' _ _ := End.ext (NatTrans.ext (funext fun _ => (extension k K C).map_add))
  commutes' r := by
    rw [Algebra.algebraMap_eq_smul_one, Algebra.algebraMap_eq_smul_one]
    apply End.ext
    apply NatTrans.ext
    funext X
    exact ((extension k K C).map_smul r (𝟙 (T.obj X))).trans
      (congrArg (r • ·) ((extension k K C).map_id _))

/-- The comparison map on endomorphisms. -/
def change : K ⊗[k] End T →ₐ[k] End (T ⋙ extension k K C) :=
  Algebra.TensorProduct.lift (action _) (post k K T) (fun a _ => action_commutes _ a _)

theorem change_tmul (a : K) (s : End T) (X : J) :
    (change k K T (a ⊗ₜ[k] s)).asHom.app X =
      (extension k K C).map (s.asHom.app X) ≫ mul (free (T.obj X)) a := rfl

end CatLib.ModuleObjects.Density
