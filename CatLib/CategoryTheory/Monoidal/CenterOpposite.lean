/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-11 13:45:14 +08:00
-/
module

public import Mathlib.CategoryTheory.Monoidal.Center

/-!
# The center of the reversed tensor category

Inverting each half-braiding gives the functor `Z(C) ⥤ Z(Cᴹᵒᵖ)`. Its
tensorator `Y ⊗ X ≅ X ⊗ Y` is the inverse crossing of `X` over `Y`.
This convention identifies left and right translations on the regular
bimodule by the original half-braiding `X ⊗ m ≅ m ⊗ X`.
-/

@[expose] public section
noncomputable section
namespace CatLib
open CategoryTheory MonoidalCategory MonoidalOpposite Functor.LaxMonoidal
set_option backward.isDefEq.respectTransparency false

namespace CenterOpposite
variable {C : Type*} [Category* C] [MonoidalCategory C]

theorem inv_halfBraiding_tensor {X : C} (b : HalfBraiding X) (Y Z : C) :
    (b.β (Y ⊗ Z)).inv = (α_ Y Z X).hom ≫ (Y ◁ (b.β Z).inv) ≫ (α_ Y X Z).inv ≫
      ((b.β Y).inv ▷ Z) ≫ (α_ X Y Z).hom := by
  apply (cancel_epi (b.β (Y ⊗ Z)).hom).mp
  rw [Iso.hom_inv_id, b.monoidal]
  simp

theorem inv_halfBraiding_naturality {X : C} (b : HalfBraiding X) {Y Z : C} (f : Y ⟶ Z) :
    f ▷ X ≫ (b.β Z).inv = (b.β Y).inv ≫ X ◁ f := by
  rw [Iso.eq_inv_comp, ← Category.assoc, ← b.naturality, Category.assoc, Iso.hom_inv_id,
    Category.comp_id]

/-- Reverse a half-braiding via `β'(U) = β(U)⁻¹`. -/
def obj (X : Center C) : Center Cᴹᵒᵖ :=
  ⟨mop X.1, {
    β U := (X.2.β U.unmop).symm.mop
    monoidal U V := Quiver.Hom.unmop_inj (inv_halfBraiding_tensor X.2 V.unmop U.unmop)
    naturality f := Quiver.Hom.unmop_inj (inv_halfBraiding_naturality X.2 f.unmop) }⟩

/-- Invert the crossing again to recover an object of `Z(C)`. -/
def unobj (X : Center Cᴹᵒᵖ) : Center C :=
  ⟨unmop X.1, {
    β U := (X.2.β (mop U)).symm.unmop
    monoidal U V := congrArg Quiver.Hom.unmop (inv_halfBraiding_tensor X.2 (mop V) (mop U))
    naturality f := congrArg Quiver.Hom.unmop (inv_halfBraiding_naturality X.2 f.mop) }⟩

theorem inv_halfBraiding_comm {X Y : Center C} (f : X ⟶ Y) (U : C) :
    U ◁ f.f ≫ (Y.2.β U).inv = (X.2.β U).inv ≫ f.f ▷ U := by
  rw [Iso.eq_inv_comp, ← Category.assoc, ← f.comm, Category.assoc, Iso.hom_inv_id,
    Category.comp_id]

variable (C) in
/-- Inverting half-braidings takes the center of `C` to that of `Cᴹᵒᵖ`. -/
def functor : Center C ⥤ Center Cᴹᵒᵖ where
  obj := obj
  map f := ⟨f.f.mop, fun U => Quiver.Hom.unmop_inj (inv_halfBraiding_comm f U.unmop)⟩

instance : (functor C).IsEquivalence where
  faithful := ⟨fun h => Center.ext _ _ (congrArg (fun f => f.f.unmop) h)⟩
  full := ⟨fun f => ⟨⟨f.f.unmop, fun U =>
    congrArg Quiver.Hom.unmop (inv_halfBraiding_comm f (mop U))⟩, Center.ext _ _ rfl⟩⟩
  essSurj := ⟨fun X => ⟨unobj X, ⟨Iso.refl X⟩⟩⟩

/-- The tensorator in the reversed tensor category is `β(X,Y)⁻¹`. -/
def tensorIso (X Y : Center C) : (functor C).obj X ⊗ (functor C).obj Y ≅ (functor C).obj (X ⊗ Y) := by
  let f := (β_ X Y).inv
  refine @Center.isoMk _ _ _ _ _ ⟨f.f.mop, fun U => ?_⟩ ?_
  case refine_2 => exact ((Center.forget C).mapIso (β_ X Y).symm).mop.isIso_hom
  apply Quiver.Hom.unmop_inj
  have h := inv_halfBraiding_comm f U.unmop
  simp only [Center.tensor_β Y X, Iso.trans_inv, Iso.symm_inv, whiskerLeftIso_inv,
    whiskerRightIso_inv, Category.assoc] at h
  simp only [Center.tensor_β, Iso.trans_hom, Iso.symm_hom, whiskerLeftIso_hom,
    whiskerRightIso_hom, unmop_comp, Category.assoc]
  exact h

/-- Reversing a central morphism leaves its underlying arrow unchanged. -/
@[simp] theorem map_f {X Y : Center C} (f : X ⟶ Y) : ((functor C).map f).f = f.f.mop := rfl

@[simp] theorem obj_fst (X : Center C) : ((functor C).obj X).1 = mop X.1 := rfl

@[simp] theorem tensorIso_hom_f (X Y : Center C) :
    (tensorIso X Y).hom.f = (β_ X Y).inv.f.mop := rfl

/-- The tensorator and unit map are the tensorator and unit of `mopFunctor`
on the reverse-braided center. -/
instance : (functor C).Monoidal := by
  letI := reverseBraiding (Center C)
  let U := mopFunctor (Center C)
  refine Functor.CoreMonoidal.toMonoidal {
    εIso := Iso.refl _
    μIso := tensorIso
    μIso_hom_natural_left := ?_
    μIso_hom_natural_right := ?_
    associativity := ?_
    left_unitality := ?_
    right_unitality := ?_ }
  · intro X Y f Z
    apply Center.ext
    exact congrArg (fun t => t.unmop.f.mop) (μ_natural_left U f Z)
  · intro X Y Z f
    apply Center.ext
    exact congrArg (fun t => t.unmop.f.mop) (μ_natural_right U Z f)
  · intro X Y Z
    apply Center.ext
    apply Quiver.Hom.unmop_inj
    have h := congrArg (fun t => t.unmop.f) (associativity U X Y Z)
    simp only [Center.comp_f, Center.associator_hom_f, Center.associator_inv_f,
      Center.whiskerRight_f, Center.whiskerLeft_f, unmop_comp, unmop_whiskerLeft,
      unmop_whiskerRight, unmop_hom_associator] at h ⊢
    exact h
  · intro X
    apply Center.ext
    exact congrArg (fun t => t.unmop.f.mop) (left_unitality U X)
  · intro X
    apply Center.ext
    exact congrArg (fun t => t.unmop.f.mop) (right_unitality U X)

/-- The tensorator `μ(X,Y)` is the inverse half-braiding of `X` on `Y`. -/
@[simp] theorem μ_unmop (X Y : Center C) :
    (μ (functor C) X Y).f.unmop = (X.2.β Y.1).inv := by
  change (β_ X Y).inv.f = _
  apply (cancel_epi (X.2.β Y.1).hom).mp
  rw [Iso.hom_inv_id]
  exact congrArg Center.Hom.f (β_ X Y).hom_inv_id


/-- Reversing the braiding on the source, `Z(C)ʳᵉᵛ ≃ᵇʳ Z(Cᴹᵒᵖ)`. -/
@[instance_reducible] def braided :
    letI := reverseBraiding (Center C)
    (functor C).Braided := by
  letI := reverseBraiding (Center C)
  refine { (inferInstance : (functor C).Monoidal) with braided := ?_ }
  intro X Y
  apply Center.ext
  apply Quiver.Hom.unmop_inj
  simp only [Center.comp_f, unmop_comp, μ_unmop, map_f]
  change (X.2.β Y.1).inv ≫ (Center.braiding Y X).inv.f =
    (X.2.β Y.1).inv ≫ (Y.2.β X.1).inv
  congr 1
  apply (cancel_epi (Y.2.β X.1).hom).mp
  rw [Iso.hom_inv_id]
  exact congrArg Center.Hom.f (Center.braiding Y X).hom_inv_id

end CenterOpposite
end CatLib
