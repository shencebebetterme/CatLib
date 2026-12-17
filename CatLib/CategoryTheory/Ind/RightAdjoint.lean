/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-12 18:06:39 +08:00
-/
module

public import CatLib.CategoryTheory.Ind.Extension
public import Mathlib.CategoryTheory.Limits.Preserves.Opposites

/-! # A right exact functor extends to a left adjoint

For a functor F defined on the original finitely cocomplete category
the presheaf A ↦ Hom(F(A), Z) is left exact and hence an ind-object.
This gives the value of the right adjoint at Z.
-/

@[expose] public section
noncomputable section
namespace CatLib.IndTensor
open CategoryTheory Limits Opposite
set_option backward.isDefEq.respectTransparency false
universe u v w
variable {C : Type u} [SmallCategory C]
local notation "J" => Ind.yoneda (C := C)

variable {D : Type v} [Category.{u} D] [HasColimits D] (F : C ⥤ D) (Z : D)

/-- Representability of the restriction of the Hom presheaf to C. -/
structure RelativeHom where
  obj : Ind C
  equiv : ∀ A : C, ((J).obj A ⟶ obj) ≃ (F.obj A ⟶ Z)
  natural : ∀ {A B : C} (a : A ⟶ B) (x : (J).obj B ⟶ obj),
    equiv A ((J).map a ≫ x) = F.map a ≫ equiv B x

/-- A left exact presheaf is an ind-object. -/
def relativeHom [HasFiniteColimits C] [PreservesFiniteColimits F] : RelativeHom F Z := by
  let H := F.op ⋙ yoneda.obj Z
  let := preservesFiniteLimits_op F
  let P : ObjectProperty.FullSubcategory (IsIndObject (C := C)) :=
    ⟨H,(isIndObject_iff_preservesFiniteLimits _).mpr inferInstance⟩
  let R := (Ind.equivalence C).inverse.obj P
  let e : (Ind.inclusion C).obj R ≅ H :=
    (ObjectProperty.ι _).mapIso ((Ind.equivalence C).counitIso.app P)
  exact {
    obj := R
    equiv := fun A => (points A R).trans (e.app (op A)).toEquiv
    natural := by
      intro A B a x
      change e.hom.app (op A) (points A R _) = _
      rw [points_pre]
      exact e.hom.naturality_apply a.op (points B R x)
  }

namespace RelativeHom
variable {F Z} (r : RelativeHom F Z) {X : Ind C}

/-- A map to the representing object induces a compatible family. -/
def uncurry (f : X ⟶ r.obj) : (extend F).obj X ⟶ Z :=
  legDesc F (𝟭 D) (fun A x => r.equiv A (x ≫ f)) (by
    intro A B a x
    change F.map a ≫ _ = _
    rw [Category.assoc, r.natural])

@[reassoc] theorem leg_uncurry (f : X ⟶ r.obj) {A : C} (x : (J).obj A ⟶ X) :
    leg F x ≫ r.uncurry f = r.equiv A (x ≫ f) :=
  leg_legDesc F (𝟭 D) _ _ x

/-- Transpose a map from the pointwise extension by evaluating it on the legs. -/
def curry (f : (extend F).obj X ⟶ Z) : X ⟶ r.obj :=
  desc (fun A x => (r.equiv A).symm (leg F x ≫ f)) (by
    intro A B a x
    apply (r.equiv A).injective
    rw [r.natural, Equiv.apply_symm_apply, Equiv.apply_symm_apply, leg_pre_assoc])

@[reassoc] theorem comp_curry (f : (extend F).obj X ⟶ Z) {A : C} (x : (J).obj A ⟶ X) :
    x ≫ r.curry f = (r.equiv A).symm (leg F x ≫ f) :=
  comp_desc _ _ x

/-- The adjunction on all ind-objects. -/
def representable : ((extend F).op ⋙ yoneda.obj Z).RepresentableBy r.obj where
  homEquiv := {
    toFun := r.uncurry
    invFun := r.curry
    left_inv f := by
      apply hom_ext
      intro A x
      rw [r.comp_curry, r.leg_uncurry, Equiv.symm_apply_apply]
    right_inv f := by
      apply leg_ext F (𝟭 D)
      intro A x
      rw [Functor.id_map, r.leg_uncurry, r.comp_curry, Equiv.apply_symm_apply]
  }
  homEquiv_comp := by
    intro X Y f g
    change r.uncurry (f ≫ g) = (extend F).map f ≫ r.uncurry g
    apply leg_ext F (𝟭 D)
    intro A x
    rw [Functor.id_map, r.leg_uncurry, leg_post_assoc, r.leg_uncurry, Category.assoc]

end RelativeHom

theorem extend_leftAdjoint [HasFiniteColimits C] [PreservesFiniteColimits F] :
    (extend F).IsLeftAdjoint := by
  apply CategoryTheory.Functor.isLeftAdjoint_of_rightAdjointObjIsDefined_eq_top
  funext Z
  exact propext (iff_true_intro (relativeHom F Z).representable.isRepresentable)

end CatLib.IndTensor
