/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-10 01:26:05 +08:00
-/
module

public import CatLib.TensorCategory.Module.CentralFamilies
public import CatLib.TensorCategory.Module.RegularAlgebraModule
import Mathlib.Tactic.CategoryTheory.Monoidal.Basic

/-! # Central maps as operations on right modules

For `z : UZ → A`, crossing `Z` past a right module and acting by `z` gives
a family `Z ⊗ M → M`. Its value on the regular module recovers `z` by
inserting the algebra unit. This realizes the full center on the module
category of an internal algebra (Davydov, *Centre of an algebra*, §6).
-/

@[expose] public section
noncomputable section
namespace CatLib.FullCenter
open CategoryTheory MonoidalCategory MonoidalLeftAction MonObj
open scoped MonoidalLeftAction
set_option backward.isDefEq.respectTransparency false
variable {C : Type*} [Category* C] [MonoidalCategory C] {A : C} [MonObj A] {Z : Center C}

/-- The regular module `A_A` with action given by multiplication. -/
abbrev regular (A : C) [MonObj A] : RightModules A := RightModules.regular A

/-- Every action is a module map from `UM ⊙ A` onto `M`. -/
abbrev actionMap (M : RightModules A) : M.A ⊙ₗ regular A ⟶ M := RightModules.actionMap M

/-- Move `Z` past `M` and then act by `z`, obtaining `ρ_M (id ⊗ z)c_{Z,M}`. -/
def operation (z : Z.1 ⟶ A) (M : RightModules A) : Z.1 ⊗ M.A ⟶ M.A :=
  (Z.2.β M.A).hom ≫ M.A ◁ z ≫ M.a

@[reassoc] theorem operation_natural (z : Z.1 ⟶ A) {M N : RightModules A} (f : M ⟶ N) :
    Z.1 ◁ f.f ≫ operation z N = operation z M ≫ f.f := by
  simp only [operation, Z.2.naturality_assoc, Category.assoc, ← RightModules.hom_comm A f,
    whisker_exchange_assoc]

@[reassoc] theorem operation_tensor (z : Z.1 ⟶ A) (x : C) (M : RightModules A) :
    operation z (x ⊙ₗ M) = (α_ Z.1 x M.A).inv ≫ (Z.2.β x).hom ▷ M.A ≫
      (α_ x Z.1 M.A).hom ≫ x ◁ operation z M := by
  change (Z.2.β (x ⊗ M.A)).hom ≫ (x ⊗ M.A) ◁ z ≫ (α_ x M.A A).hom ≫ x ◁ M.a = _
  rw [Z.2.monoidal]
  simp only [Category.assoc, associator_naturality_right_assoc, Iso.inv_hom_id_assoc,
    operation, whiskerLeft_comp]

/-- A central map acts by right-linear maps on every module. -/
def operationHom (z : Z.1 ⟶ A) (central : IsCentralMap A Z z) (M : RightModules A) :
    Z.1 ⊙ₗ M ⟶ M where
  f := operation z M
  h := by
    change operation z M ▷ A ≫ M.a = ((α_ _ _ _).hom ≫ Z.1 ◁ M.a) ≫ operation z M
    -- Naturality applies to the multiplication map from the free module.
    have n : Z.1 ◁ M.a ≫ operation z M = operation z (M.A ⊙ₗ regular A) ≫ M.a :=
      operation_natural z (actionMap M)
    have reg : operation z (regular A) = z ▷ A ≫ μ[A] := central.symm
    rw [Category.assoc, n, operation_tensor, reg]
    simp only [Category.assoc, operation, comp_whiskerRight, whiskerLeft_comp]
    change _ = (α_ Z.1 M.A A).hom ≫ (α_ Z.1 M.A A).inv ≫
      (Z.2.β M.A).hom ▷ A ≫ (α_ M.A Z.1 A).hom ≫ M.A ◁ z ▷ A ≫ M.A ◁ μ[A] ≫ M.a
    rw [Iso.hom_inv_id_assoc, ← associator_naturality_middle_assoc]
    have ass := M.action.assoc
    change M.A ◁ μ[A] ≫ M.a = _ at ass
    rw [ass]
    monoidal

/-- Central maps into `A` act on the whole module category `C_A`. -/
def toFamily (z : Z.1 ⟶ A) (central : IsCentralMap A Z z) : ModuleCentralFamily (RightModules A) Z where
  transformation := {
    app M := operationHom z central M
    naturality {M N} f := by
      apply Monad.Algebra.Hom.ext
      change (𝟙 _ ⊗ₘ f.f) ≫ operation z N = operation z M ≫ f.f
      rw [id_tensorHom, operation_natural] }
  compatible x M := by
    apply Monad.Algebra.Hom.ext
    change operation z (x ⊙ₗ M) = ((α_ _ _ _).inv ≫ ((Z.2.β x).hom ⊗ₘ 𝟙 _) ≫ (α_ _ _ _).hom) ≫
      (𝟙 x ⊗ₘ operation z M)
    simp only [tensorHom_id, id_tensorHom, Category.assoc, operation_tensor]

/-- Evaluating at `1_A` means inserting `η_A` in the regular module. -/
def atAlgebraUnit (t : ModuleCentralFamily (RightModules A) Z) : Z.1 ⟶ A :=
  (ρ_ Z.1).inv ≫ Z.1 ◁ η[A] ≫ (t.transformation.app (regular A)).f

/-- Right linearity on the regular module determines its whole component
by its value on the unit, `φ_A = μ_A (z ⊗ id)`. -/
theorem regular_component (t : ModuleCentralFamily (RightModules A) Z) :
    atAlgebraUnit t ▷ A ≫ μ[A] = (t.transformation.app (regular A)).f := by
  let p := t.transformation.app (regular A)
  have lin : p.f ▷ A ≫ μ[A] = ((α_ Z.1 A A).hom ≫ Z.1 ◁ μ[A]) ≫ p.f := p.h
  change ((ρ_ Z.1).inv ≫ Z.1 ◁ η[A] ≫ p.f) ▷ A ≫ μ[A] = p.f
  rw [comp_whiskerRight, comp_whiskerRight, Category.assoc, Category.assoc, lin]
  rw [← Category.assoc _ _ p.f, ← Category.assoc _ _ p.f]
  suffices e : (ρ_ Z.1).inv ▷ A ≫ (Z.1 ◁ η[A]) ▷ A ≫ (α_ Z.1 A A).hom ≫ Z.1 ◁ μ[A] = 𝟙 _ by
    simpa only [Category.assoc, Category.id_comp] using e =≫ p.f
  rw [associator_naturality_middle_assoc, ← whiskerLeft_comp, MonObj.one_mul]
  monoidal

/-- A compatible family on right modules is uniquely determined by its value
on the algebra unit, on every carrier `φ_M = ρ_M (id ⊗ z)c_{Z,M}`. -/
theorem operation_atAlgebraUnit (t : ModuleCentralFamily (RightModules A) Z) (M : RightModules A) :
    operation (atAlgebraUnit t) M = (t.transformation.app M).f := by
  let e := (ρ_ M.A).inv ≫ M.A ◁ η[A]
  have split : e ≫ M.a = 𝟙 _ := M.unit
  have comp := congrArg (fun g => g.f) (t.compatible M.A (regular A))
  change (t.transformation.app (M.A ⊙ₗ regular A)).f =
    ((α_ Z.1 M.A A).inv ≫ ((Z.2.β M.A).hom ⊗ₘ 𝟙 A) ≫ (α_ M.A Z.1 A).hom) ≫
      (𝟙 M.A ⊗ₘ (t.transformation.app (regular A)).f) at comp
  have nat := congrArg (fun g => g.f) (t.transformation.naturality (actionMap M))
  change (𝟙 Z.1 ⊗ₘ M.a) ≫ (t.transformation.app M).f =
    (t.transformation.app (M.A ⊙ₗ regular A)).f ≫ M.a at nat
  calc
    _ = Z.1 ◁ e ≫ (t.transformation.app (M.A ⊙ₗ regular A)).f ≫ M.a := by
      rw [comp, id_tensorHom, tensorHom_id]
      unfold operation atAlgebraUnit e
      simp only [Category.assoc, whiskerLeft_comp]
      erw [associator_inv_naturality_right_assoc, whisker_exchange_assoc (Z.2.β M.A).hom η[A],
        associator_naturality_right_assoc]
      monoidal
    _ = _ := by rw [← nat, id_tensorHom, ← whiskerLeft_comp_assoc, split, whiskerLeft_id, Category.id_comp]

/-- The two descriptions of the regular component prove centrality of the extracted map. -/
theorem atAlgebraUnit_central (t : ModuleCentralFamily (RightModules A) Z) :
    IsCentralMap A Z (atAlgebraUnit t) :=
  (regular_component t).trans (operation_atAlgebraUnit t (regular A)).symm

@[simp] theorem atAlgebraUnit_toFamily (z : Z.1 ⟶ A) (h : IsCentralMap A Z z) :
    atAlgebraUnit (toFamily z h) = z := by
  change (ρ_ Z.1).inv ≫ Z.1 ◁ η[A] ≫ operation z (regular A) = z
  rw [show operation z (regular A) = z ▷ A ≫ μ[A] from h.symm, whisker_exchange_assoc]
  erw [MonObj.mul_one A]
  monoidal

/-- The full center of `A` represents the central operations on `C_A`. -/
def familyEquiv : {z : Z.1 ⟶ A // IsCentralMap A Z z} ≃ ModuleCentralFamily (RightModules A) Z where
  toFun z := toFamily z.val z.property
  invFun t := ⟨atAlgebraUnit t, atAlgebraUnit_central t⟩
  left_inv z := Subtype.ext (atAlgebraUnit_toFamily z.1 z.2)
  right_inv t := ModuleCentralFamily.ext fun M => Monad.Algebra.Hom.ext (operation_atAlgebraUnit t M)

/-- Pulling back a central map along `f : Z' → Z` precomposes its operation
on every module with `f ⊗ id_M`. -/
theorem operationHom_precomp {X : Center C} (f : X ⟶ Z) (z : Z.1 ⟶ A) (h : IsCentralMap A Z z)
    (M : RightModules A) : operationHom (f.f ≫ z) (precomp f h) M = f.f ⊵ₗ M ≫ operationHom z h M := by
  apply Monad.Algebra.Hom.ext
  change (X.2.β M.A).hom ≫ M.A ◁ (f.f ≫ z) ≫ M.a =
    (f.f ⊗ₘ 𝟙 M.A) ≫ (Z.2.β M.A).hom ≫ M.A ◁ z ≫ M.a
  rw [tensorHom_id, Center.Hom.comm_assoc, whiskerLeft_comp, Category.assoc]

/-- The unit of the algebra acts by the module-category unitor `𝟙 ⊙ M ≅ M`. -/
theorem operationHom_unit (M : RightModules A) :
    operationHom (Z := 𝟙_ (Center C)) η[A] unit_central M = (λₗ[C] M).hom := by
  apply Monad.Algebra.Hom.ext
  change ((λ_ M.A).hom ≫ (ρ_ M.A).inv) ≫ M.A ◁ η[A] ≫ M.a = (λ_ M.A).hom
  have u : M.A ◁ η[A] ≫ M.a = (ρ_ M.A).hom := M.action.unit
  rw [u, Category.assoc, Iso.inv_hom_id, Category.comp_id]

/-- Multiplication of central maps acts by composition, with `y` acting first. -/
theorem operationHom_product {X Y : Center C} (x : X.1 ⟶ A) (y : Y.1 ⟶ A)
    (hx : IsCentralMap A X x) (hy : IsCentralMap A Y y) (M : RightModules A) :
    operationHom (Z := X ⊗ Y) (product x y) (product_central hx hy) M =
      (αₗ X.1 Y.1 M).hom ≫ X.1 ⊴ₗ operationHom y hy M ≫ operationHom x hx M := by
  apply Monad.Algebra.Hom.ext
  let a := operation x M
  have lin : a ▷ A ≫ M.a = (α_ X.1 M.A A).hom ≫ X.1 ◁ M.a ≫ a := by
    rw [← Category.assoc]
    exact RightModules.hom_comm A (operationHom x hx M)
  have mov : X.1 ◁ M.a ≫ a = (α_ X.1 M.A A).inv ≫ a ▷ A ≫ M.a := by rw [lin, Iso.inv_hom_id_assoc]
  change (((α_ X.1 Y.1 M.A).hom ≫ X.1 ◁ (Y.2.β M.A).hom ≫ (α_ X.1 M.A Y.1).inv ≫
    (X.2.β M.A).hom ▷ Y.1 ≫ (α_ M.A X.1 Y.1).hom) ≫ M.A ◁ product x y ≫ M.a) =
    (α_ X.1 Y.1 M.A).hom ≫ (𝟙 X.1 ⊗ₘ operation y M) ≫ a
  rw [id_tensorHom, operation, whiskerLeft_comp, whiskerLeft_comp]
  simp only [Category.assoc]
  rw [mov, associator_inv_naturality_right_assoc, whisker_exchange_assoc a y]
  dsimp only [a, operation, product]
  simp only [comp_whiskerRight, Category.assoc, whiskerLeft_comp, MonoidalCategory.tensorHom_def]
  rw [← whisker_exchange_assoc M.a y]
  have ass : M.a ▷ A ≫ M.a = (α_ M.A A A).hom ≫ M.A ◁ μ[A] ≫ M.a := by
    rw [← Category.assoc]
    exact M.assoc.symm
  rw [ass]
  erw [associator_naturality_right_assoc M.A A y, associator_naturality_middle_assoc M.A x Y.1]

end CatLib.FullCenter
