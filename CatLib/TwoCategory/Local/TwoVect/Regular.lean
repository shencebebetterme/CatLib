/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-12 18:43:06 +08:00
-/
module

public import CatLib.TwoCategory.Local.TwoVect.Bicategory
public import CatLib.TwoCategory.Modules.Regular
public import CatLib.CategoryTheory.Monoidal.Centralizer.Basic

/-! # The local regular module

On a braided category the regular action carries the double braiding.
We verify both non-strict action diagrams of Davydov–Nikshych,
Definition 4.1, for their Example 4.3.
-/

@[expose] public section
noncomputable section
namespace CatLib.TwoCategory.TwoVect.BraidedModCat
open CategoryTheory MonoidalCategory BraidedCategory
set_option backward.isDefEq.respectTransparency false
universe v u w

section
variable {C : Type*} [Category* C] [MonoidalCategory C] [BraidedCategory C]

/-- The regular module automorphism at `(X,m)` is the double braiding. -/
def regularIso (C : Type*) [Category* C] [MonoidalCategory C] [BraidedCategory C] :
    ActionIso C C :=
  NatIso.ofComponents (fun p => doubleBraiding p.1 p.2) (by
    rintro ⟨X,m⟩ ⟨Y,n⟩ ⟨f,g⟩
    change (f ▷ m ≫ Y ◁ g) ≫ (β_ Y n).hom ≫ (β_ n Y).hom =
      ((β_ X m).hom ≫ (β_ m X).hom) ≫ f ▷ m ≫ Y ◁ g
    simp only [Category.assoc, braiding_naturality_right_assoc,
      braiding_naturality_left_assoc, braiding_naturality_left])

theorem regular_slide (X Y m : C) :
    (doubleBraiding X (Y ⊗ m)).hom ≫ (α_ X Y m).inv ≫ (β_ Y X).inv ▷ m ≫ (α_ Y X m).hom =
    (α_ X Y m).inv ≫ (β_ X Y).hom ▷ m ≫ (α_ Y X m).hom ≫ Y ◁ (doubleBraiding X m).hom := by
  simp [doubleBraiding]

theorem regular_tensor (X Y m : C) :
    (doubleBraiding (X ⊗ Y) m).hom ≫ (β_ X Y).hom ▷ m ≫ (α_ Y X m).hom =
    (β_ Y X).inv ▷ m ≫ (α_ Y X m).hom ≫ Y ◁ (doubleBraiding X m).hom ≫
      (doubleBraiding Y (X ⊗ m)).hom := by
  have slide : Y ◁ (doubleBraiding X m).hom ≫ (doubleBraiding Y (X ⊗ m)).hom =
      (doubleBraiding Y (X ⊗ m)).hom ≫ Y ◁ (doubleBraiding X m).hom := by
    unfold doubleBraiding
    rw [Iso.trans_hom, Iso.trans_hom, braiding_naturality_right_assoc,
      braiding_naturality_left, Category.assoc]
  rw [slide, doubleBraiding, Iso.trans_hom, Category.assoc,
    ← braiding_naturality_right_assoc, braiding_tensor_left_hom_assoc,
    ← hexagon_forward_assoc, hexagon_forward, ← braiding_naturality_right_assoc]
  simp [doubleBraiding]

/-- Double braiding satisfies the unit, slide and product equations
for a regular left action, without any semisimplicity hypothesis. -/
def regularBraiding (C : Type*) [Category* C] [MonoidalCategory C] [BraidedCategory C] :
    ModuleBraiding C C :=
  ⟨regularIso C, {
    unit m := Iso.ext (by
      change (β_ (𝟙_ C) m).hom ≫ (β_ m (𝟙_ C)).hom = 𝟙 _
      simp)
    slide X Y m := Iso.ext (regular_slide X Y m)
    tensor X Y m := Iso.ext (regular_tensor X Y m) }⟩

end

variable (k : Type w) [Field k] (C : Type u) [Category.{v} C] [MultifusionCategory k C]
    [BraidedCategory C]

/-- The regular braided module category with its standard holonomy. -/
def regular : BraidedModCat.{v,u} k C :=
  ⟨ModCat.regular k C, regularBraiding C⟩

@[simp] theorem regular_σ (X m : C) :
    (regular k C).σ X m = (doubleBraiding X m).hom := rfl

end CatLib.TwoCategory.TwoVect.BraidedModCat
