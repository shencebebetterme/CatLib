/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-25 14:53:23 +08:00
-/
module

public import CatLib.CategoryTheory.Abelian.Watts.Groups


/-! # The contravariant coefficient is the value at the regular module

Identify the coefficient of any Hom presentation with F(R). This
also computes the isomorphism on elements without using any choice
of presentation in the formula.
-/

@[expose] public section
noncomputable section
namespace CatLib.Watts
open CategoryTheory Category Limits Opposite
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 500000

universe u v w
variable {S R : Type u} [Ring S] [Ring R]
  {C : Type v} [Category.{u} C] [Preadditive C]

open ModuleEilenbergWatts

variable (F : (ModuleCat.{u} R)ᵒᵖ ⥤ AddCommGrpCat.{u}) [F.Additive]

/-- Right multiplication in R acts from the left on F(R). -/
def inputAction : R →+* End (F.obj (op (regular R))) where
  toFun a := End.of (F.map (rmul a).op)
  map_one' := by rw [rmul_one, op_id, F.map_id]; rfl
  map_mul' a b := by rw [rmul_mul, op_comp, F.map_comp]; rfl
  map_zero' := by rw [rmul_zero]; change End.of (F.map 0) = _; rw [F.map_zero]; rfl
  map_add' a b := by rw [rmul_add, op_add, F.map_add]; rfl

/-- The canonical representing module. -/
abbrev coefficient := ModuleCat.mkOfSMul (inputAction F)

theorem coefficient_smul (a : R) (x : coefficient F) :
    (a • x : coefficient F) = F.map (rmul a).op x := rfl

variable {F} {B : ModuleCat.{u} R} (e : F ≅ preadditiveYoneda.obj B)

/-- Evaluation of the comparison at the regular module, followed by
evaluation at 1. -/
def coefficientEquiv : coefficient F ≃ₗ[R] B where
  __ := (e.app (op (regular R))).addCommGroupIsoToAddEquiv.trans (evalOne B)
  map_smul' a x := by
    let y : regular R ⟶ B := e.hom.app (op (regular R)) x
    change evalOne B (e.hom.app _ (F.map (rmul a).op x)) = a • evalOne B y
    have h := CategoryTheory.congr_fun (e.hom.naturality (rmul a).op) x
    change e.hom.app _ (F.map (rmul a).op x) = rmul a ≫ y at h
    rw [h, evalOne_rmul]

theorem coefficientEquiv_apply (x : coefficient F) :
    coefficientEquiv e x = (show regular R ⟶ B from e.hom.app (op (regular R)) x) (1 : R) :=
  rfl

/-- The natural isomorphism with Hom into F(R). -/
def atRegular : F ≅ preadditiveYoneda.obj (coefficient F) :=
  e ≪≫ preadditiveYoneda.mapIso (coefficientEquiv e).toModuleIso.symm

theorem atRegular_apply (X : ModuleCat.{u} R) (x : F.obj (op X)) (y : X) :
    (show X ⟶ coefficient F from (atRegular e).hom.app (op X) x) y =
      F.map (element y).op x := by
  apply (coefficientEquiv e).injective
  let f : X ⟶ B := e.hom.app (op X) x
  change coefficientEquiv e ((coefficientEquiv e).symm (f y)) = _
  rw [LinearEquiv.apply_symm_apply, coefficientEquiv_apply]
  have h := CategoryTheory.congr_fun (e.hom.naturality (element y).op) x
  change e.hom.app _ (F.map (element y).op x) = element y ≫ f at h
  rw [h]
  change f y = f ((1 : R) • y)
  rw [one_smul]

variable (F)

/-- Watts's contravariant Hom presentation with the stated coefficient. -/
def represent (h : Continuous F) : F ≅ preadditiveYoneda.obj (coefficient F) :=
  atRegular (Classical.choice ((groupsOp F).mp h).choose_spec)

theorem represent_apply (h : Continuous F) (X : ModuleCat.{u} R)
    (x : F.obj (op X)) (y : X) :
    (show X ⟶ coefficient F from (represent F h).hom.app (op X) x) y =
      F.map (element y).op x := atRegular_apply _ X x y

theorem represent_iff : Continuous F ↔ Nonempty (F ≅ preadditiveYoneda.obj (coefficient F)) :=
  ⟨fun h => ⟨represent F h⟩, fun h => (groupsOp F).mpr ⟨_,h⟩⟩

end CatLib.Watts
