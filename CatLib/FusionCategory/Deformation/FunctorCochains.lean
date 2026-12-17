/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-11 11:23:09 +08:00
-/
module

public import Mathlib.CategoryTheory.Monoidal.Multifunctor
public import Mathlib.CategoryTheory.Monoidal.Linear
public import Mathlib.CategoryTheory.Linear.FunctorCategory
public import Mathlib.LinearAlgebra.Quotient.Basic

/-! # Conventional Davydov–Yetter cochains in degrees one to three

For any strong monoidal `F : C ⥤ D`, with `D` linear, use the tensorator to
write the usual endomorphisms as natural maps `FX ⊗ FY ⟶ F(X ⊗ Y)`.
The two differentials are alternating sums on the actual curried functors.
The associators in the second differential allow non-strict categories.

See Etingof, Nikshych and Ostrik, *On fusion categories*, §7.1, and
Faitg, Gainutdinov and Schweigert, *Davydov–Yetter cohomology and relative
homological algebra*, §2.
-/

@[expose] public section
noncomputable section
namespace CatLib.DavydovYetter
open CategoryTheory MonoidalCategory Functor.LaxMonoidal
open Functor.LaxMonoidal.ofBifunctor
set_option backward.isDefEq.respectTransparency false

variable {C D : Type*} [Category* C] [Category* D] [MonoidalCategory C] [MonoidalCategory D]
    (F : C ⥤ D)

/-- Natural two-cochains `FX ⊗ FY ⟶ F(X ⊗ Y)` in tensorator coordinates. -/
abbrev TwoCochain := curriedTensorPre F ⟶ curriedTensorPost F

/-- Components in the two-variable tensorator coordinates. -/
abbrev TwoCochain.atPair {F : C ⥤ D} (t : TwoCochain F) (X Y : C) :
    F.obj X ⊗ F.obj Y ⟶ F.obj (X ⊗ Y) := (t.app X).app Y

/-- Postcompose on the tensor product in the source. -/
def postDerivative (a : F ⟶ F) : curriedTensorPost F ⟶ curriedTensorPost F :=
  curriedTensorPostFunctor.map a

omit [MonoidalCategory D] in
@[simp] theorem postDerivative_app (a : F ⟶ F) (X Y : C) :
    ((postDerivative F a).app X).app Y = a.app (X ⊗ Y) := rfl

/-- Natural three-cochains `(FX ⊗ FY) ⊗ FZ ⟶ F(X ⊗ (Y ⊗ Z))`. -/
abbrev ThreeCochain := curriedTensorPrePre F ⟶ curriedTensorPostPost' F

variable [Preadditive D] [MonoidalPreadditive D]

/-- Differentiating `a_X ⊗ a_Y` at `a = 𝟙` gives the sum of two whiskerings. -/
def tensorDerivative (a : F ⟶ F) : curriedTensorPre F ⟶ curriedTensorPre F where
  app X := {
    app Y := a.app X ▷ F.obj Y + F.obj X ◁ a.app Y
    naturality := by
      intro Y Z g
      change F.obj X ◁ F.map g ≫ (_ + _) = (_ + _) ≫ F.obj X ◁ F.map g
      rw [Preadditive.comp_add,Preadditive.add_comp,whisker_exchange,
        ← whiskerLeft_comp,← whiskerLeft_comp,a.naturality] }
  naturality := by
    intro X X' f
    ext Y
    change F.map f ▷ F.obj Y ≫ (a.app X' ▷ F.obj Y + F.obj X' ◁ a.app Y) =
      (a.app X ▷ F.obj Y + F.obj X ◁ a.app Y) ≫ F.map f ▷ F.obj Y
    rw [Preadditive.comp_add,Preadditive.add_comp,whisker_exchange,
      ← comp_whiskerRight,← comp_whiskerRight,a.naturality]

variable (k : Type*) [CommRing k] [Linear k D] [MonoidalLinear k D] [F.Monoidal]

/-- The differential `d₁ a = (a_X ⊗ 1 + 1 ⊗ a_Y) ≫ μ - μ ≫ a_(X ⊗ Y)`. -/
def d₁ : (F ⟶ F) →ₗ[k] TwoCochain F where
  toFun a := tensorDerivative F a ≫ (Functor.curriedTensorPreIsoPost F).hom -
    (Functor.curriedTensorPreIsoPost F).hom ≫ postDerivative F a
  map_add' := by
    intro a b
    ext X Y
    simp [tensorDerivative]
    abel
  map_smul' := by
    intro r a
    ext X Y
    simp [tensorDerivative,smul_add,smul_sub]

theorem d₁_app (a : F ⟶ F) (X Y : C) :
    ((d₁ F k a).app X).app Y =
      (a.app X ▷ F.obj Y + F.obj X ◁ a.app Y) ≫ μ F X Y -
        μ F X Y ≫ a.app (X ⊗ Y) := rfl

/-- The differential `d₂ t` is the variation of the right side of the
associativity hexagon minus that of the left side. -/
def d₂ : TwoCochain F →ₗ[k] ThreeCochain F where
  toFun t :=
    let m := (Functor.curriedTensorPreIsoPost F).hom
    secondMap₁ F ≫ (secondMap₂ t ≫ secondMap₃ m + secondMap₂ m ≫ secondMap₃ t) -
      (firstMap₁ t ≫ firstMap₂ m + firstMap₁ m ≫ firstMap₂ t) ≫ firstMap₃ F
  map_add' := by
    intro t u
    ext X Y Z
    simp
    abel
  map_smul' := by
    intro r t
    ext X Y Z
    simp [smul_add,smul_sub]

theorem d₂_app (t : TwoCochain F) (X Y Z : C) :
    (((d₂ F k t).app X).app Y).app Z =
      (α_ (F.obj X) (F.obj Y) (F.obj Z)).hom ≫
        (F.obj X ◁ t.atPair Y Z ≫ μ F X (Y ⊗ Z) +
          F.obj X ◁ μ F Y Z ≫ t.atPair X (Y ⊗ Z)) -
      (t.atPair X Y ▷ F.obj Z ≫ μ F (X ⊗ Y) Z +
        μ F X Y ▷ F.obj Z ≫ t.atPair (X ⊗ Y) Z) ≫ F.map (α_ X Y Z).hom := rfl

/-- The standard endomorphism coordinates on two-cochains correspond by
postcomposition with the tensorator `μ : FX ⊗ FY ≅ F(X ⊗ Y)`. -/
def twoCochainEquiv : (curriedTensorPre F ⟶ curriedTensorPre F) ≃ₗ[k] TwoCochain F :=
  Linear.homCongr k (Iso.refl _) (Functor.curriedTensorPreIsoPost F)


omit [Preadditive D] [MonoidalPreadditive D] [Linear k D] [MonoidalLinear k D] [F.Monoidal] in
theorem TwoCochain.natural {F : C ⥤ D} (t : TwoCochain F) {X Y X' Y' : C}
    (f : X ⟶ Y) (g : X' ⟶ Y') :
    (F.map f ⊗ₘ F.map g) ≫ t.atPair Y Y' = t.atPair X X' ≫ F.map (f ⊗ₘ g) := by
  have h₁ : F.map f ▷ F.obj X' ≫ t.atPair Y X' = t.atPair X X' ≫ F.map (f ▷ X') :=
    NatTrans.congr_app (t.naturality f) X'
  have h₂ : F.obj Y ◁ F.map g ≫ t.atPair Y Y' = t.atPair Y X' ≫ F.map (Y ◁ g) :=
    (t.app Y).naturality g
  rw [tensorHom_def, tensorHom_def, Functor.map_comp, Category.assoc, h₂,
    ← Category.assoc, h₁, Category.assoc]

omit [Linear k D] [MonoidalLinear k D] [F.Monoidal] in
private theorem left_sub {X Y Z : D} (f g : Y ⟶ Z) :
    X ◁ (f - g) = X ◁ f - X ◁ g := (tensorLeft X).map_sub

omit [Linear k D] [MonoidalLinear k D] [F.Monoidal] in
private theorem sub_right {X Y Z : D} (f g : Y ⟶ Z) :
    (f - g) ▷ X = f ▷ X - g ▷ X := (tensorRight X).map_sub

/-- The alternating faces cancel, including the non-strict associators. -/
theorem d₂_d₁ (a : F ⟶ F) : d₂ F k (d₁ F k a) = 0 := by
  ext X Y Z
  change (((d₂ F k (d₁ F k a)).app X).app Y).app Z = 0
  rw [d₂_app]
  simp only [TwoCochain.atPair, d₁_app, Preadditive.comp_sub, Preadditive.sub_comp,
    Preadditive.add_comp, Preadditive.comp_add, left_sub, sub_right,
    MonoidalPreadditive.whiskerLeft_add, MonoidalPreadditive.add_whiskerRight,
    whiskerLeft_comp, comp_whiskerRight, Category.assoc]
  rw [← whisker_exchange_assoc (μ F X Y) (a.app Z),
    whisker_exchange_assoc (a.app X) (μ F Y Z), ← a.naturality (α_ X Y Z).hom]
  simp only [associativity, associativity_assoc, associator_naturality_left_assoc,
    associator_naturality_middle_assoc, associator_naturality_right_assoc]
  abel

/-- Closed variations of the tensor comparison, `ker d₂`. -/
abbrev TwoCocycles := LinearMap.ker (d₂ F k)

/-- Infinitesimal changes of coordinates, `im d₁ ⊆ ker d₂`. -/
def boundaries : Submodule k (TwoCocycles F k) :=
  LinearMap.range ((d₁ F k).codRestrict _ (d₂_d₁ F k))

/-- Second Davydov–Yetter cohomology `ker d₂ / im d₁`. -/
abbrev H2 := TwoCocycles F k ⧸ boundaries F k

/-- The class of a closed two-cochain. -/
def classOf (x : TwoCocycles F k) : H2 F k := Submodule.Quotient.mk x

theorem classOf_eq_iff (x y : TwoCocycles F k) :
    classOf F k x = classOf F k y ↔ ∃ a : F ⟶ F, d₁ F k a = x.val - y.val := by
  rw [classOf, classOf, Submodule.Quotient.eq]
  exact ⟨fun ⟨a, h⟩ => ⟨a, congrArg Subtype.val h⟩, fun ⟨a, h⟩ => ⟨a, Subtype.ext h⟩⟩

theorem surjective_classOf : Function.Surjective (classOf F k) :=
  Submodule.Quotient.mk_surjective _

end CatLib.DavydovYetter
