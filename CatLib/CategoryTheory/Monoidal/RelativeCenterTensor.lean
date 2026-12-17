/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-09 18:59:16 +08:00
-/
module

public import CatLib.CategoryTheory.Monoidal.RelativeCenter
public import Mathlib.CategoryTheory.Monoidal.Transport

/-! # Tensoring relative half-braidings

To move a tensor product past an object in the image of a functor, move
the two factors in turn. The interchange equation is the coherence
calculation needed for the two relative hexagons.
-/

@[expose] public section
noncomputable section
open CategoryTheory MonoidalCategory
set_option backward.defeqAttrib.useBackward true
set_option backward.isDefEq.respectTransparency false
namespace CatLib
variable {C : Type*} [Category* C] [MonoidalCategory C]
namespace RelativeHalfBraiding

/-- Move a product of two objects past one test object. -/
def crossProduct {X Y T : C} (x : X ⊗ T ≅ T ⊗ X) (y : Y ⊗ T ≅ T ⊗ Y) :
    (X ⊗ Y) ⊗ T ≅ T ⊗ (X ⊗ Y) :=
  α_ _ _ _ ≪≫ whiskerLeftIso X y ≪≫ (α_ _ _ _).symm ≪≫ whiskerRightIso x Y ≪≫ α_ _ _ _

/-- Move an object past a product of two test objects. -/
def crossTests {X S T : C} (x : X ⊗ S ≅ S ⊗ X) (y : X ⊗ T ≅ T ⊗ X) :
    X ⊗ (S ⊗ T) ≅ (S ⊗ T) ⊗ X :=
  (α_ _ _ _).symm ≪≫ whiskerRightIso x T ≪≫ α_ _ _ _ ≪≫ whiskerLeftIso S y ≪≫ (α_ _ _ _).symm

/-- Intertwining each individual crossing intertwines their product. -/
theorem crossProduct_natural {X Y T U : C} {x : X ⊗ T ≅ T ⊗ X} {x' : X ⊗ U ≅ U ⊗ X}
    {y : Y ⊗ T ≅ T ⊗ Y} {y' : Y ⊗ U ≅ U ⊗ Y} (f : T ⟶ U)
    (hx : X ◁ f ≫ x'.hom = x.hom ≫ f ▷ X) (hy : Y ◁ f ≫ y'.hom = y.hom ≫ f ▷ Y) :
    (X ⊗ Y) ◁ f ≫ (crossProduct x' y').hom = (crossProduct x y).hom ≫ f ▷ (X ⊗ Y) := by
  dsimp only [crossProduct, Iso.trans_hom, whiskerLeftIso_hom, Iso.symm_hom, whiskerRightIso_hom]
  calc
    _ = 𝟙 _ ⊗≫ X ◁ (Y ◁ f ≫ y'.hom) ⊗≫ x'.hom ▷ Y ⊗≫ 𝟙 _ := by monoidal
    _ = 𝟙 _ ⊗≫ X ◁ y.hom ⊗≫ (X ◁ f ≫ x'.hom) ▷ Y ⊗≫ 𝟙 _ := by rw [hy]; monoidal
    _ = _ := by rw [hx]; monoidal

/-- Moving two objects across two test objects gives the same crossing in either order. -/
theorem crossProduct_crossTests {X Y S T : C} (xs : X ⊗ S ≅ S ⊗ X) (xt : X ⊗ T ≅ T ⊗ X)
    (ys : Y ⊗ S ≅ S ⊗ Y) (yt : Y ⊗ T ≅ T ⊗ Y) :
    (crossProduct (crossTests xs xt) (crossTests ys yt)).hom =
      (crossTests (crossProduct xs ys) (crossProduct xt yt)).hom := by
  dsimp only [crossProduct, crossTests, Iso.trans_hom, whiskerLeftIso_hom, Iso.symm_hom, whiskerRightIso_hom]
  calc
    _ = 𝟙 _ ⊗≫ X ◁ ys.hom ▷ T ⊗≫ (_ ◁ yt.hom ≫ xs.hom ▷ _) ⊗≫ S ◁ xt.hom ▷ Y ⊗≫ 𝟙 _ := by monoidal
    _ = _ := by rw [whisker_exchange]; monoidal

variable {D : Type*} [Category* D] [MonoidalCategory D] {F : D ⥤ C} [F.Monoidal]

/-- The relative half-braiding on a tensor product works for any strong monoidal functor. -/
def tensor {X Y : C} (x : RelativeHalfBraiding F X) (y : RelativeHalfBraiding F Y) :
    RelativeHalfBraiding F (X ⊗ Y) where
  β U := crossProduct (x.β U) (y.β U)
  naturality f := crossProduct_natural (F.map f) (x.naturality f) (y.naturality f)
  monoidal U V := by
    have h := crossProduct_natural (Functor.Monoidal.μIso F U V).hom (x := crossTests (x.β U) (x.β V))
      (x' := x.β (U ⊗ V)) (y := crossTests (y.β U) (y.β V)) (y' := y.β (U ⊗ V))
      (by simpa [crossTests] using x.monoidal U V) (by simpa [crossTests] using y.monoidal U V)
    rw [crossProduct_crossTests] at h
    simpa [crossTests] using h

end RelativeHalfBraiding

namespace RelativeCenter
open RelativeHalfBraiding
variable {D : Type*} [Category* D] [MonoidalCategory D] {F : D ⥤ C} [F.Monoidal]

/-- Lift an underlying isomorphism whose forward map intertwines the relative crossings. -/
def isoMk {X Y : RelativeCenter F} (e : X.1 ≅ Y.1)
    (comm : ∀ U, e.hom ▷ F.obj U ≫ (Y.2.β U).hom = (X.2.β U).hom ≫ F.obj U ◁ e.hom) :
    X ≅ Y where
  hom := ⟨e.hom, comm⟩
  inv := ⟨e.inv, fun U => by
    apply (cancel_epi (e.hom ▷ F.obj U)).mp
    rw [← Category.assoc, ← comp_whiskerRight, Iso.hom_inv_id, id_whiskerRight, Category.id_comp,
      ← Category.assoc, comm, Category.assoc, ← whiskerLeft_comp, Iso.hom_inv_id, whiskerLeft_id, Category.comp_id]⟩
  hom_inv_id := Hom.ext e.hom_inv_id
  inv_hom_id := Hom.ext e.inv_hom_id

/-- The half-braiding on the tensor product moves its factors in turn. -/
def tensorObj (X Y : RelativeCenter F) : RelativeCenter F := ⟨X.1 ⊗ Y.1, X.2.tensor Y.2⟩

/-- Left whiskering of a morphism preserving the relative half-braiding. -/
def whiskerL (X : RelativeCenter F) {Y Z : RelativeCenter F} (f : Y ⟶ Z) :
    tensorObj X Y ⟶ tensorObj X Z where
  f := X.1 ◁ f.f
  comm U := by
    dsimp only [tensorObj, RelativeHalfBraiding.tensor, crossProduct, Iso.trans_hom,
      whiskerLeftIso_hom, Iso.symm_hom, whiskerRightIso_hom]
    calc
      _ = 𝟙 _ ⊗≫ X.1 ◁ (f.f ▷ F.obj U ≫ (Z.2.β U).hom) ⊗≫ (X.2.β U).hom ▷ Z.1 ⊗≫ 𝟙 _ := by monoidal
      _ = 𝟙 _ ⊗≫ X.1 ◁ (Y.2.β U).hom ⊗≫ ((X.1 ⊗ F.obj U) ◁ f.f ≫ (X.2.β U).hom ▷ Z.1) ⊗≫ 𝟙 _ := by
        rw [f.comm]; monoidal
      _ = _ := by rw [whisker_exchange]; monoidal

/-- Right whiskering of a morphism preserving the relative half-braiding. -/
def whiskerR {X Y : RelativeCenter F} (f : X ⟶ Y) (Z : RelativeCenter F) :
    tensorObj X Z ⟶ tensorObj Y Z where
  f := f.f ▷ Z.1
  comm U := by
    dsimp only [tensorObj, RelativeHalfBraiding.tensor, crossProduct, Iso.trans_hom,
      whiskerLeftIso_hom, Iso.symm_hom, whiskerRightIso_hom]
    calc
      _ = 𝟙 _ ⊗≫ (f.f ▷ (Z.1 ⊗ F.obj U) ≫ Y.1 ◁ (Z.2.β U).hom) ⊗≫ (Y.2.β U).hom ▷ Z.1 ⊗≫ 𝟙 _ := by monoidal
      _ = 𝟙 _ ⊗≫ X.1 ◁ (Z.2.β U).hom ⊗≫ (f.f ▷ F.obj U ≫ (Y.2.β U).hom) ▷ Z.1 ⊗≫ 𝟙 _ := by
        rw [← whisker_exchange]; monoidal
      _ = _ := by rw [f.comm]; monoidal

/-- The relative half-braiding on the unit is the restriction of the ordinary one. -/
abbrev unitObj : RelativeCenter F := (restrict F).obj (𝟙_ (Center C))

instance : MonoidalCategoryStruct (RelativeCenter F) where
  tensorObj := tensorObj
  whiskerLeft X _ _ f := whiskerL X f
  whiskerRight f Y := whiskerR f Y
  tensorUnit := unitObj
  associator X Y Z := isoMk (α_ X.1 Y.1 Z.1) fun U => by
    dsimp only [tensorObj, RelativeHalfBraiding.tensor, crossProduct, Iso.trans_hom,
      whiskerLeftIso_hom, Iso.symm_hom, whiskerRightIso_hom]
    monoidal
  leftUnitor X := isoMk (λ_ X.1) fun U => by
    dsimp only [unitObj, restrict, tensorObj, RelativeHalfBraiding.tensor, crossProduct,
      Center.tensorUnit_β, Iso.trans_hom, whiskerLeftIso_hom, Iso.symm_hom, whiskerRightIso_hom]
    monoidal
  rightUnitor X := isoMk (ρ_ X.1) fun U => by
    dsimp only [unitObj, restrict, tensorObj, RelativeHalfBraiding.tensor, crossProduct,
      Center.tensorUnit_β, Iso.trans_hom, whiskerLeftIso_hom, Iso.symm_hom, whiskerRightIso_hom]
    monoidal

/-- Forgetting the half-braiding preserves the tensor operations and coherence maps. -/
def inducing : Monoidal.InducingFunctorData (forget F) where
  μIso _ _ := Iso.refl _
  εIso := Iso.refl _
  whiskerLeft_eq X _ _ f := by change X.1 ◁ f.f = 𝟙 _ ≫ X.1 ◁ f.f ≫ 𝟙 _; simp
  whiskerRight_eq f Y := by change f.f ▷ Y.1 = 𝟙 _ ≫ f.f ▷ Y.1 ≫ 𝟙 _; simp
  tensorHom_eq f g := by
    change _ = 𝟙 _ ≫ (f.f ⊗ₘ g.f) ≫ 𝟙 _
    rw [Category.id_comp, Category.comp_id]
    exact (tensorHom_def f.f g.f).symm
  associator_eq X Y Z := by
    change (α_ X.1 Y.1 Z.1).hom = (𝟙 _ ≫ (𝟙 _ ⊗ₘ 𝟙 _)) ≫ (α_ X.1 Y.1 Z.1).hom ≫ (𝟙 _ ⊗ₘ 𝟙 _) ≫ 𝟙 _
    simp
  leftUnitor_eq X := by
    change (λ_ X.1).hom = (𝟙 _ ≫ (𝟙 _ ⊗ₘ 𝟙 _)) ≫ (λ_ X.1).hom
    simp
  rightUnitor_eq X := by
    change (ρ_ X.1).hom = (𝟙 _ ≫ (𝟙 _ ⊗ₘ 𝟙 _)) ≫ (ρ_ X.1).hom
    simp

instance : MonoidalCategory (RelativeCenter F) := Monoidal.induced (forget F) inducing
instance : (forget F).Monoidal := Monoidal.fromInducedMonoidal (forget F) inducing

instance : (restrict F).Monoidal :=
  Functor.CoreMonoidal.toMonoidal {
    εIso := Iso.refl _
    μIso := fun _ _ => Iso.refl _
    μIso_hom_natural_left := fun f Y => by
      apply Hom.ext
      change f.f ▷ Y.1 ≫ 𝟙 _ = 𝟙 _ ≫ f.f ▷ Y.1
      simp
    μIso_hom_natural_right := fun X f => by
      apply Hom.ext
      change X.1 ◁ f.f ≫ 𝟙 _ = 𝟙 _ ≫ X.1 ◁ f.f
      simp
    associativity := fun X Y Z => by
      apply Hom.ext
      change 𝟙 _ ▷ Z.1 ≫ 𝟙 _ ≫ (α_ X.1 Y.1 Z.1).hom = (α_ X.1 Y.1 Z.1).hom ≫ X.1 ◁ 𝟙 _ ≫ 𝟙 _
      simp
    left_unitality := fun X => by
      apply Hom.ext
      change (λ_ X.1).hom = 𝟙 _ ▷ X.1 ≫ 𝟙 _ ≫ (λ_ X.1).hom
      simp
    right_unitality := fun X => by
      apply Hom.ext
      change (ρ_ X.1).hom = X.1 ◁ 𝟙 _ ≫ 𝟙 _ ≫ (ρ_ X.1).hom
      simp }

end RelativeCenter
end CatLib
