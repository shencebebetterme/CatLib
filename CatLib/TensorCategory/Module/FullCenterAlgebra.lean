/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-10 00:49:01 +08:00
-/
module

public import CatLib.TensorCategory.Module.FullCenter
import Mathlib.Tactic.CategoryTheory.Monoidal.Basic

/-! # The full center is a commutative algebra

Central maps are closed under multiplication. Their representing object
therefore carries a multiplication, and moving either input around the
other proves commutativity for the braiding of the Drinfeld center.
-/

@[expose] public section
noncomputable section
namespace CatLib.FullCenter
open CategoryTheory MonoidalCategory MonObj
set_option backward.isDefEq.respectTransparency false
variable {C : Type*} [Category* C] [MonoidalCategory C] {A : C} [MonObj A]

/-- Multiply two maps into the algebra, `x ⋆ y = μ ∘ (x ⊗ y)`. -/
def product {X Y : C} (x : X ⟶ A) (y : Y ⟶ A) : X ⊗ Y ⟶ A := (x ⊗ₘ y) ≫ μ[A]

private theorem product_preLeft {X Y W : C} (f : W ⟶ X) (x : X ⟶ A) (y : Y ⟶ A) :
    product (f ≫ x) y = f ▷ Y ≫ product x y := by
  simp [product, MonoidalCategory.tensorHom_def]

private theorem product_preRight {X Y W : C} (f : W ⟶ Y) (x : X ⟶ A) (y : Y ⟶ A) :
    product x (f ≫ y) = X ◁ f ≫ product x y := by
  simp [product, MonoidalCategory.tensorHom_def']

private theorem product_assoc {X Y Z : C} (x : X ⟶ A) (y : Y ⟶ A) (z : Z ⟶ A) :
    product (product x y) z = (α_ X Y Z).hom ≫ product x (product y z) := by
  unfold product
  rw [show (((x ⊗ₘ y) ≫ μ[A]) ⊗ₘ z) = ((x ⊗ₘ y) ⊗ₘ z) ≫ μ[A] ▷ A by
    rw [← tensorHom_id, tensorHom_comp_tensorHom, Category.comp_id]]
  rw [show (x ⊗ₘ ((y ⊗ₘ z) ≫ μ[A])) = (x ⊗ₘ (y ⊗ₘ z)) ≫ A ◁ μ[A] by
    rw [← id_tensorHom, tensorHom_comp_tensorHom, Category.comp_id]]
  simp only [Category.assoc, MonObj.mul_assoc, associator_naturality_assoc]

private theorem centralProduct_iff {Z : Center C} (z : Z.1 ⟶ A) :
    IsCentralMap A Z z ↔ product z (𝟙 A) = (Z.2.β A).hom ≫ product (𝟙 A) z := by
  simp [IsCentralMap, product]

/-- The unit `η : 𝟙 ⟶ A` defines a central map on the unit half-braiding. -/
theorem unit_central : IsCentralMap A (𝟙_ (Center C)) η[A] := by
  change η[A] ▷ A ≫ μ[A] = ((λ_ A).hom ≫ (ρ_ A).inv) ≫ A ◁ η[A] ≫ μ[A]
  simp

/-- The product of central maps is central for the tensor product half-braiding. -/
theorem product_central {X Y : Center C} {x : X.1 ⟶ A} {y : Y.1 ⟶ A}
    (hx : IsCentralMap A X x) (hy : IsCentralMap A Y y) :
    IsCentralMap A (X ⊗ Y) (product x y) := by
  rw [centralProduct_iff] at hx hy ⊢
  have mid : product x (product (𝟙 A) y) =
      (α_ X.1 A Y.1).inv ≫ product (product x (𝟙 A)) y := by
    rw [product_assoc, Iso.inv_hom_id_assoc]
  change _ = ((α_ X.1 Y.1 A).hom ≫ X.1 ◁ (Y.2.β A).hom ≫ (α_ X.1 A Y.1).inv ≫
    (X.2.β A).hom ▷ Y.1 ≫ (α_ A X.1 Y.1).hom) ≫ _
  rw [product_assoc, hy, product_preRight, mid, hx, product_preLeft, product_assoc]
  simp only [Category.assoc]

/-- A central input passes any other input using the half-braiding. -/
theorem product_crossing {X Y : Center C} {x : X.1 ⟶ A} (hx : IsCentralMap A X x) (y : Y.1 ⟶ A) :
    product x y = (X.2.β Y.1).hom ≫ product y x := by
  unfold IsCentralMap at hx
  rw [product, MonoidalCategory.tensorHom_def', Category.assoc, hx, HalfBraiding.naturality_assoc]
  rw [product, MonoidalCategory.tensorHom_def, Category.assoc]

variable (P : FullCenter A)
local notation "mZ" => FullCenter.lift P (Z := P.obj ⊗ P.obj) (product P.map P.map)
  (product_central (X := P.obj) (Y := P.obj) P.central P.central)

/-- The algebra structure is uniquely specified by `ζ η_Z = η_A` and
`ζ μ_Z = μ_A(ζ ⊗ ζ)` for the universal map `ζ : UZ(A) ⟶ A`. -/
instance algebra : MonObj P.obj where
  one := P.lift _ unit_central
  mul := P.lift _ (product_central P.central P.central)
  one_mul := by
    apply P.hom_ext
    change (((P.lift _ unit_central).f ▷ P.obj.1) ≫ (mZ).f) ≫ P.map = (λ_ P.obj.1).hom ≫ P.map
    rw [Category.assoc, P.fac, ← product_preLeft, P.fac]
    simp only [product, MonoidalCategory.tensorHom_def', Category.assoc, MonObj.one_mul]
    exact leftUnitor_naturality P.map
  mul_one := by
    apply P.hom_ext
    change ((P.obj.1 ◁ (P.lift _ unit_central).f) ≫ (mZ).f) ≫ P.map = (ρ_ P.obj.1).hom ≫ P.map
    rw [Category.assoc, P.fac, ← product_preRight, P.fac]
    simp only [product, MonoidalCategory.tensorHom_def, Category.assoc, MonObj.mul_one]
    exact rightUnitor_naturality P.map
  mul_assoc := by
    apply P.hom_ext
    change (((mZ).f ▷ P.obj.1) ≫ (mZ).f) ≫ P.map =
      ((α_ P.obj.1 P.obj.1 P.obj.1).hom ≫ P.obj.1 ◁ (mZ).f ≫ (mZ).f) ≫ P.map
    simp only [Category.assoc, P.fac, ← product_preLeft, ← product_preRight, product_assoc]

/-- The multiplication is commutative for the Drinfeld center braiding. -/
instance commAlgebra : IsCommMonObj P.obj where
  mul_comm := by
    apply P.hom_ext
    change ((P.obj.2.β P.obj.1).hom ≫ (mZ).f) ≫ P.map = (mZ).f ≫ P.map
    rw [Category.assoc, P.fac]
    exact (product_crossing P.central P.map).symm

end CatLib.FullCenter
