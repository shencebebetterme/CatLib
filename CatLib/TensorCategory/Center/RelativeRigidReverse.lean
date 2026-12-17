/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-11 23:57:56 +08:00
-/
module

public import CatLib.CategoryTheory.Monoidal.RelativeCenterTensor
public import CatLib.CategoryTheory.Monoidal.ReverseFunctor
public import CatLib.FusionCategory.ReverseTensor

/-! # Reversing relative half-braidings

Reverse the order of the tensor products in both categories and invert
the crossings. In particular, an exact pairing for the reversed functor
gives an exact pairing in the opposite order for the original functor.
-/

@[expose] public section
noncomputable section
namespace CatLib
open CategoryTheory MonoidalCategory MonoidalOpposite
set_option backward.isDefEq.respectTransparency false

variable {C D : Type*} [Category* C] [Category* D] [MonoidalCategory C] [MonoidalCategory D]
    {F : C ⥤ D} [F.Monoidal]

namespace RelativeHalfBraiding
variable {X : D} (b : RelativeHalfBraiding F X)

theorem naturality_inv {U V : C} (f : U ⟶ V) :
    F.map f ▷ X ≫ (b.β V).inv = (b.β U).inv ≫ X ◁ F.map f := by
  rw [Iso.eq_inv_comp, ← Category.assoc, ← b.naturality, Category.assoc, Iso.hom_inv_id,
    Category.comp_id]

theorem monoidal_inv (U V : C) :
    (Functor.Monoidal.μIso F U V).hom ▷ X ≫ (b.β (U ⊗ V)).inv =
      (α_ (F.obj U) (F.obj V) X).hom ≫ F.obj U ◁ (b.β V).inv ≫
        (α_ (F.obj U) X (F.obj V)).inv ≫ (b.β U).inv ▷ F.obj V ≫
        (α_ X (F.obj U) (F.obj V)).hom ≫ X ◁ (Functor.Monoidal.μIso F U V).hom := by
  let e := crossTests (b.β U) (b.β V)
  let j := (Functor.Monoidal.μIso F U V).hom
  have h : X ◁ j ≫ (b.β (U ⊗ V)).hom = e.hom ≫ j ▷ X := by
    simpa only [e, crossTests, Iso.trans_hom, Iso.symm_hom, whiskerLeftIso_hom,
      whiskerRightIso_hom, Category.assoc] using b.monoidal U V
  have t : j ▷ X ≫ (b.β (U ⊗ V)).inv = e.inv ≫ X ◁ j := by
    rw [Iso.eq_inv_comp, ← Category.assoc, ← h, Category.assoc, Iso.hom_inv_id, Category.comp_id]
  simpa only [e, crossTests, Iso.trans_inv, Iso.symm_inv, whiskerLeftIso_inv,
    whiskerRightIso_inv, Category.assoc] using t

/-- Invert each crossing when both tensor products are reversed. -/
def reverse : RelativeHalfBraiding (reversedFunctor F) (mop X) where
  β U := (b.β U.unmop).symm.mop
  naturality f := Quiver.Hom.unmop_inj (b.naturality_inv f.unmop)
  monoidal U V := Quiver.Hom.unmop_inj (b.monoidal_inv V.unmop U.unmop)

/-- Undo tensor reversal on a family of relative crossings. -/
def unreverse {Y : Dᴹᵒᵖ} (c : RelativeHalfBraiding (reversedFunctor F) Y) :
    RelativeHalfBraiding F Y.unmop where
  β U := (c.β (mop U)).symm.unmop
  naturality f := congrArg Quiver.Hom.unmop (c.naturality_inv f.mop)
  monoidal U V := congrArg Quiver.Hom.unmop (c.monoidal_inv (mop V) (mop U))

end RelativeHalfBraiding

namespace RelativeCenter

/-- Undo tensor reversal on a relative central object. -/
def unreverse (Z : RelativeCenter (reversedFunctor F)) : RelativeCenter F :=
  ⟨Z.1.unmop, Z.2.unreverse⟩

theorem unreverse_comm {Z W : RelativeCenter (reversedFunctor F)} (f : Z ⟶ W) (U : C) :
    f.f.unmop ▷ F.obj U ≫ ((unreverse W).2.β U).hom =
      ((unreverse Z).2.β U).hom ≫ F.obj U ◁ f.f.unmop := by
  have h : (reversedFunctor F).obj (mop U) ◁ f.f ≫ (W.2.β (mop U)).inv =
      (Z.2.β (mop U)).inv ≫ f.f ▷ (reversedFunctor F).obj (mop U) := by
    rw [Iso.eq_inv_comp, ← Category.assoc, ← f.comm, Category.assoc, Iso.hom_inv_id, Category.comp_id]
  exact congrArg Quiver.Hom.unmop h

theorem unreverse_tensor (Z W : RelativeCenter (reversedFunctor F)) (U : C) :
    ((unreverse (Z ⊗ W)).2.β U).hom = (((unreverse W ⊗ unreverse Z)).2.β U).hom := by
  change (RelativeHalfBraiding.crossProduct (Z.2.β (mop U)) (W.2.β (mop U))).inv.unmop =
    (RelativeHalfBraiding.crossProduct ((unreverse W).2.β U) ((unreverse Z).2.β U)).hom
  simp only [RelativeHalfBraiding.crossProduct, Iso.trans_hom, Iso.trans_inv, Iso.symm_hom,
    Iso.symm_inv, whiskerLeftIso_inv, whiskerRightIso_inv, whiskerLeftIso_hom, whiskerRightIso_hom,
    unmop_comp, Category.assoc]
  rfl

/-- Undoing tensor reversal exchanges the two ends of an exact pairing. -/
@[instance_reducible] def unreversePairing (Z W : RelativeCenter (reversedFunctor F))
    [ExactPairing Z W] : ExactPairing (unreverse W) (unreverse Z) where
  coevaluation' := ⟨(η_ Z W).f.unmop, fun U => by
    have h := unreverse_comm (η_ Z W) U
    rw [unreverse_tensor] at h
    exact h⟩
  evaluation' := ⟨(ε_ Z W).f.unmop, fun U => by
    have h := unreverse_comm (ε_ Z W) U
    rw [unreverse_tensor] at h
    exact h⟩
  coevaluation_evaluation' := Hom.ext (congrArg (fun f => f.f.unmop)
    (ExactPairing.evaluation_coevaluation Z W))
  evaluation_coevaluation' := Hom.ext (congrArg (fun f => f.f.unmop)
    (ExactPairing.coevaluation_evaluation Z W))

end RelativeCenter
end CatLib
