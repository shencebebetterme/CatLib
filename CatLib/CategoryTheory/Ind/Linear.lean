/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-12 18:14:57 +08:00
-/
module

public import CatLib.CategoryTheory.Ind.Symmetry
public import Mathlib.CategoryTheory.Center.Linear
public import Mathlib.CategoryTheory.Monoidal.Linear
public import Mathlib.CategoryTheory.Monoidal.Closed.Braided

/-! # Linear structure of the ind-completion

Extend the central scalar action by evaluating it on every representable
point. This makes both the inclusion and the tensor product linear for
mathlib's preadditive structure on Ind.
-/

@[expose] public section
noncomputable section
namespace CatLib.IndTensor
open CategoryTheory Limits Opposite MonoidalCategory
set_option backward.isDefEq.respectTransparency false
universe u v w
variable {C : Type u} [SmallCategory C]
local notation "J" => Ind.yoneda (C := C)

variable [Abelian C] {A B : C} {X Y : Ind C}

scoped instance additive : (J).Additive :=
  CategoryTheory.Functor.additive_of_preserves_binary_products _

variable (k : Type w) [CommRing k] [Linear k C]

/-- Scalar multiplication acts on an arbitrary ind-object by its effect
on representable points. -/
def scalar (r : k) : CatCenter (Ind C) :=
  .of {
    app X := desc (fun A x => (J).map (r • 𝟙 A) ≫ x) (by
      intros
      rw [← Functor.map_comp_assoc, ← Category.assoc _ ((J).map _) _, ← Functor.map_comp,
        Linear.comp_smul, Linear.smul_comp, Category.id_comp, Category.comp_id])
    naturality := by
      intro X Y f
      apply hom_ext
      intros
      rw [← Category.assoc, comp_desc, comp_desc_assoc, Category.assoc]
  }

theorem comp_scalar (r : k) (x : (J).obj A ⟶ X) :
    x ≫ (scalar k r).app X = (J).map (r • 𝟙 A) ≫ x :=
  comp_desc (X := X) (Y := X) (fun A y => (J).map (r • 𝟙 A) ≫ y)
    (by
      intros
      rw [← Functor.map_comp_assoc, ← Category.assoc _ ((J).map _) _, ← Functor.map_comp,
        Linear.comp_smul, Linear.smul_comp, Category.id_comp, Category.comp_id]) x

def scalarAction : k →+* CatCenter (Ind C) where
  toFun := scalar k
  map_one' := by
    ext X
    apply hom_ext
    intro A x
    rw [comp_scalar, one_smul, (J).map_id, Category.id_comp]
    exact (Category.comp_id x).symm
  map_mul' r s := by
    ext X
    apply hom_ext
    intro A x
    rw [CatCenter.mul_app, comp_scalar, ← Category.assoc x, comp_scalar k r x, Category.assoc, comp_scalar k s x,
      ← Functor.map_comp_assoc, Linear.smul_comp, Category.id_comp, smul_smul]
  map_zero' := by
    ext X
    apply hom_ext
    intro A x
    rw [comp_scalar, zero_smul, Functor.map_zero, zero_comp]
    exact comp_zero.symm
  map_add' r s := by
    ext X
    apply hom_ext
    intro A x
    change x ≫ (scalar k (r+s)).app X = x ≫ ((scalar k r).app X + (scalar k s).app X)
    rw [Preadditive.comp_add, comp_scalar, comp_scalar, comp_scalar, add_smul, Functor.map_add,
      Preadditive.add_comp]

scoped instance linear : Linear k (Ind C) := Linear.ofRingMorphism (scalarAction k)

scoped instance yonedaLinear : (J).Linear k where
  map_smul {A B} f r := by
    change (J).map (r • f) = (scalar k r).app ((J).obj A) ≫ (J).map f
    have e := comp_scalar k r (𝟙 ((J).obj A))
    rw [Category.id_comp, Category.comp_id] at e
    rw [e, ← Functor.map_comp, Linear.smul_comp, Category.id_comp]

variable [MonoidalCategory C] [LeftRigidCategory C] [BraidedCategory C]

omit [MonoidalCategory C] [LeftRigidCategory C] [BraidedCategory C] in
private theorem tensor_additive (F : Ind C ⥤ Ind C) [F.IsLeftAdjoint] : F.Additive := by
  have := preservesBinaryBiproducts_of_preservesBinaryCoproducts F
  exact CategoryTheory.Functor.additive_of_preservesBinaryBiproducts _

scoped instance preadditive : MonoidalPreadditive (Ind C) := by
  let (X : Ind C) := tensor_additive (tensorL X)
  let (X : Ind C) := tensor_additive (tensorR X)
  exact {
    whiskerLeft_zero := fun {X Y Z} => (tensorL X).map_zero Y Z
    zero_whiskerRight := fun {X Y Z} => (tensorR X).map_zero Y Z
    whiskerLeft_add := fun {X _ _} _ _ => (tensorL X).map_add
    add_whiskerRight := fun {X _ _} _ _ => (tensorR X).map_add
  }

variable [MonoidalPreadditive C] [MonoidalLinear k C]

omit [LeftRigidCategory C] [BraidedCategory C] in
theorem pair_smul_left (r : k) (x : (J).obj A ⟶ X) (y : (J).obj B ⟶ Y) :
    pair (r • x) y = r • pair x y := by
  rw [show r • x = (J).map (r • 𝟙 A) ≫ x by simp [Linear.smul_comp], ← pair_pre_left,
    MonoidalLinear.smul_whiskerRight, id_whiskerRight, Functor.map_smul, (J).map_id,
    Linear.smul_comp, Category.id_comp]

omit [LeftRigidCategory C] [BraidedCategory C] in
theorem pair_smul_right (r : k) (x : (J).obj A ⟶ X) (y : (J).obj B ⟶ Y) :
    pair x (r • y) = r • pair x y := by
  rw [show r • y = (J).map (r • 𝟙 B) ≫ y by simp [Linear.smul_comp], ← pair_pre_right,
    MonoidalLinear.whiskerLeft_smul, whiskerLeft_id, Functor.map_smul, (J).map_id,
    Linear.smul_comp, Category.id_comp]

scoped instance monoidalLinear : MonoidalLinear k (Ind C) where
  whiskerLeft_smul X _ _ r f := by
    change push (𝟙 X) (r • f) = r • push (𝟙 X) f
    apply product_ext
    intros
    rw [pair_push, Linear.comp_smul, Linear.comp_smul, pair_push, pair_smul_right]
  smul_whiskerRight r _ _ f X := by
    change push (r • f) (𝟙 X) = r • push f (𝟙 X)
    apply product_ext
    intros
    rw [pair_push, Linear.comp_smul, Linear.comp_smul, pair_push, pair_smul_left]

end CatLib.IndTensor
