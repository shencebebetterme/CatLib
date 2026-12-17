/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-11 11:30:02 +08:00
-/
module

public import CatLib.FusionCategory.Deformation.FunctorCochains

/-!
# Third Davydov–Yetter cohomology of a monoidal category

Use associator coordinates for `C³`, so a three-cochain is a natural family
`(X ⊗ Y) ⊗ Z ⟶ X ⊗ (Y ⊗ Z)`. We evaluate the five faces on four objects.
This keeps all associators explicit, without strictifying the category.

See Etingof, Nikshych and Ostrik, *On fusion categories*, §7.1.
-/

@[expose] public section
noncomputable section

namespace CatLib.DavydovYetter

open CategoryTheory MonoidalCategory

set_option backward.isDefEq.respectTransparency false

variable {C : Type*} [Category* C] [MonoidalCategory C]

/-- An identity-functor two-cochain acts on `X ⊗ Y`. -/
abbrev TwoCochain.atTensor (t : TwoCochain (𝟭 C)) (X Y : C) : X ⊗ Y ⟶ X ⊗ Y := t.atPair X Y

/-- Three-cochains on the identity in associator coordinates. -/
abbrev AssociatorCochain (C : Type*) [Category* C] [MonoidalCategory C] :=
  ThreeCochain (𝟭 C)

/-- The component `t(X,Y,Z)`. -/
abbrev AssociatorCochain.atTriple (t : AssociatorCochain C) (X Y Z : C) :
    (X ⊗ Y) ⊗ Z ⟶ X ⊗ (Y ⊗ Z) := ((t.app X).app Y).app Z

/-- Naturality in all three arguments. -/
theorem AssociatorCochain.natural (t : AssociatorCochain C) {X Y Z X' Y' Z' : C}
    (f : X ⟶ X') (g : Y ⟶ Y') (h : Z ⟶ Z') :
    ((f ⊗ₘ g) ⊗ₘ h) ≫ t.atTriple X' Y' Z' =
      t.atTriple X Y Z ≫ (f ⊗ₘ (g ⊗ₘ h)) := by
  have h₁ : (f ▷ Y) ▷ Z ≫ t.atTriple X' Y Z = t.atTriple X Y Z ≫ f ▷ (Y ⊗ Z) :=
    NatTrans.congr_app (NatTrans.congr_app (t.naturality f) Y) Z
  have h₂ : (X' ◁ g) ▷ Z ≫ t.atTriple X' Y' Z = t.atTriple X' Y Z ≫ X' ◁ (g ▷ Z) :=
    NatTrans.congr_app ((t.app X').naturality g) Z
  have h₃ : (X' ⊗ Y') ◁ h ≫ t.atTriple X' Y' Z' = t.atTriple X' Y' Z ≫ X' ◁ Y' ◁ h :=
    ((t.app X').app Y').naturality h
  simp only [tensorHom_def, comp_whiskerRight, whiskerLeft_comp, Category.assoc, h₃]
  rw [← Category.assoc _ (t.atTriple X' Y' Z), h₂, Category.assoc, ← Category.assoc, h₁,
    Category.assoc]

variable (C) [Preadditive C] [MonoidalPreadditive C] (k : Type*) [CommRing k]
  [Linear k C] [MonoidalLinear k C]

/-- The alternating faces of `d₃` are the three long-path and two short-path
terms in the pentagon. Its values are recorded componentwise. -/
def d₃ : AssociatorCochain C →ₗ[k]
    (∀ W X Y Z : C, ((W ⊗ X) ⊗ Y) ⊗ Z ⟶ W ⊗ (X ⊗ (Y ⊗ Z))) where
  toFun t W X Y Z :=
    t.atTriple W X Y ▷ Z ≫ (α_ W (X ⊗ Y) Z).hom ≫ W ◁ (α_ X Y Z).hom +
    (α_ W X Y).hom ▷ Z ≫ t.atTriple W (X ⊗ Y) Z ≫ W ◁ (α_ X Y Z).hom +
    (α_ W X Y).hom ▷ Z ≫ (α_ W (X ⊗ Y) Z).hom ≫ W ◁ t.atTriple X Y Z -
    (t.atTriple (W ⊗ X) Y Z ≫ (α_ W X (Y ⊗ Z)).hom +
      (α_ (W ⊗ X) Y Z).hom ≫ t.atTriple W X (Y ⊗ Z))
  map_add' := by
    intro t u
    funext W X Y Z
    simp [AssociatorCochain.atTriple]
    abel
  map_smul' := by
    intro r t
    funext W X Y Z
    simp [AssociatorCochain.atTriple, smul_add, smul_sub]

/-- On the identity functor `d₂` compares the gauge on the two parenthesizations. -/
theorem d₂_identity (t : TwoCochain (𝟭 C)) (X Y Z : C) :
    AssociatorCochain.atTriple (d₂ (𝟭 C) k t) X Y Z =
      (α_ X Y Z).hom ≫ (X ◁ t.atTensor Y Z + t.atTensor X (Y ⊗ Z)) -
      (t.atTensor X Y ▷ Z + t.atTensor (X ⊗ Y) Z) ≫ (α_ X Y Z).hom := by
  simp [AssociatorCochain.atTriple, d₂_app, TwoCochain.atTensor]

omit [Linear k C] [MonoidalLinear k C] in
private theorem wsub {X Y Z : C} (f g : Y ⟶ Z) :
    X ◁ (f - g) = X ◁ f - X ◁ g := (tensorLeft X).map_sub

omit [Linear k C] [MonoidalLinear k C] in
private theorem subw {X Y Z : C} (f g : Y ⟶ Z) :
    (f - g) ▷ X = f ▷ X - g ▷ X := (tensorRight X).map_sub

set_option maxHeartbeats 900000 in
/-- The two-cochain coboundary satisfies the linearized pentagon. -/
theorem d₃_d₂ (t : TwoCochain (𝟭 C)) : d₃ C k (d₂ (𝟭 C) k t) = 0 := by
  funext W X Y Z
  have h₁ : (α_ W X Y).hom ▷ Z ≫ t.atTensor (W ⊗ (X ⊗ Y)) Z =
      t.atTensor ((W ⊗ X) ⊗ Y) Z ≫ (α_ W X Y).hom ▷ Z :=
    NatTrans.congr_app (t.naturality (α_ W X Y).hom) Z
  have h₂ : W ◁ (α_ X Y Z).hom ≫ t.atTensor W (X ⊗ (Y ⊗ Z)) =
      t.atTensor W ((X ⊗ Y) ⊗ Z) ≫ W ◁ (α_ X Y Z).hom :=
    (t.app W).naturality (α_ X Y Z).hom
  simp only [d₃, LinearMap.coe_mk, AddHom.coe_mk, d₂_identity, Pi.zero_apply,
    Preadditive.comp_sub, Preadditive.sub_comp, Preadditive.add_comp, Preadditive.comp_add,
    wsub, subw, MonoidalPreadditive.whiskerLeft_add, MonoidalPreadditive.add_whiskerRight,
    whiskerLeft_comp, comp_whiskerRight, Category.assoc]
  rw [← Category.assoc _ (t.atTensor (W ⊗ (X ⊗ Y)) Z), h₁, Category.assoc, ← h₂]
  simp only [associator_naturality_left_assoc, associator_naturality_middle_assoc,
    associator_naturality_right, pentagon, pentagon_assoc]
  abel

/-- Infinitesimal associators satisfying the linearized pentagon, `ker d₃`. -/
abbrev ThreeCocycles := LinearMap.ker (d₃ C k)

/-- Infinitesimal gauges inside `ker d₃`. -/
def threeBoundaries : Submodule k (ThreeCocycles C k) :=
  LinearMap.range ((d₂ (𝟭 C) k).codRestrict _ (d₃_d₂ C k))

/-- Conventional third Davydov–Yetter cohomology `H³ = ker d₃ / im d₂`. -/
abbrev H3 := ThreeCocycles C k ⧸ threeBoundaries C k

/-- The third cohomology class of a closed three-cochain. -/
def classOf₃ (x : ThreeCocycles C k) : H3 C k := Submodule.Quotient.mk x

theorem classOf₃_eq_iff (x y : ThreeCocycles C k) :
    classOf₃ C k x = classOf₃ C k y ↔ ∃ t : TwoCochain (𝟭 C),
      d₂ (𝟭 C) k t = x.val - y.val := by
  rw [classOf₃, classOf₃, Submodule.Quotient.eq]
  exact ⟨fun ⟨a, h⟩ => ⟨a, congrArg Subtype.val h⟩, fun ⟨a, h⟩ => ⟨a, Subtype.ext h⟩⟩

end CatLib.DavydovYetter
