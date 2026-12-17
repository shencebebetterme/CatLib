/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-12 18:12:07 +08:00
-/
module

public import CatLib.FusionCategory.Symmetric.Condensation
public import Mathlib.CategoryTheory.Monoidal.CommMon_

/-! # Changing coefficients between free modules in a symmetric category

A point of the general linear group over a commutative algebra A
is an automorphism of the free A-module. Coefficients of a map
of free modules are obtained by restricting it to the generators.
Applying an algebra map to those coefficients commutes with composition.
-/

@[expose] public section
noncomputable section
namespace CatLib.Supergroup
open CategoryTheory MonoidalCategory Limits MonObj
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 500000

variable {C : Type*} [Category* C] [MonoidalCategory C] [SymmetricCategory C]

/-- Free modules over a commutative algebra, with the usual symmetry. -/
abbrev free (A : CommMon C) := LocalModules.symmetricFree A.X

variable {A B R : CommMon C} {X Y Z : C}

/-- The matrix of coefficients of a linear map between free modules. -/
def coeff (A : CommMon C) (X Y : C) :
    ((free A).obj X ⟶ (free A).obj Y) ≃ (X ⟶ Y ⊗ A.X) :=
  let T := rightModuleMonad A.X
  let e : ((free A).obj X ⟶ (free A).obj Y) ≃ (T.free.obj X ⟶ T.free.obj Y) :=
    ⟨fun f => f.hom, fun f => ObjectProperty.homMk f, fun _ => rfl, fun _ => rfl⟩
  e.trans (T.adj.homEquiv X (T.free.obj Y))

/-- Postcompose each coefficient by a morphism of algebras. -/
def change (u : A ⟶ B) (f : (free A).obj X ⟶ (free A).obj Y) :
    (free B).obj X ⟶ (free B).obj Y :=
  (coeff B X Y).symm (coeff A X Y f ≫ Y ◁ u.hom.hom)

theorem coeff_change (u : A ⟶ B) (f : (free A).obj X ⟶ (free A).obj Y) :
    coeff B X Y (change u f) = coeff A X Y f ≫ Y ◁ u.hom.hom :=
  (coeff B X Y).apply_symm_apply _

@[simp] theorem change_id_coeff (f : (free A).obj X ⟶ (free A).obj Y) :
    change (𝟙 A) f = f := by
  apply (coeff A X Y).injective
  simp [coeff_change]

@[simp] theorem change_trans (u : A ⟶ B) (v : B ⟶ R)
    (f : (free A).obj X ⟶ (free A).obj Y) :
    change v (change u f) = change (u ≫ v) f := by
  apply (coeff R X Y).injective
  simp [coeff_change]

theorem coeff_apply (f : (free A).obj X ⟶ (free A).obj Y) :
    coeff A X Y f = (rightModuleMonad A.X).η.app X ≫ f.hom.f := by
  simp only [coeff, Equiv.trans_apply, Monad.adj, Adjunction.mkOfHomEquiv_homEquiv, Equiv.coe_fn_mk]
  rfl

theorem coeff_map (A : CommMon C) (f : X ⟶ Y) :
    coeff A X Y ((free A).map f) = f ≫ (rightModuleMonad A.X).η.app Y := by
  rw [coeff_apply]
  exact ((rightModuleMonad A.X).η.naturality f).symm

@[simp] theorem change_map (u : A ⟶ B) (f : X ⟶ Y) :
    change u ((free A).map f) = (free B).map f := by
  apply (coeff B X Y).injective
  rw [coeff_change, coeff_map, coeff_map]
  change (f ≫ (ρ_ Y).inv ≫ Y ◁ η[A.X]) ≫ Y ◁ u.hom.hom =
    f ≫ (ρ_ Y).inv ≫ Y ◁ η[B.X]
  rw [Category.assoc, Category.assoc, ← whiskerLeft_comp, IsMonHom.one_hom]

@[simp] theorem change_id (u : A ⟶ B) (X : C) :
    change u (𝟙 ((free A).obj X)) = 𝟙 ((free B).obj X) := by
  simpa using change_map u (𝟙 X)

theorem coeff_comp (f : (free A).obj X ⟶ (free A).obj Y)
    (g : (free A).obj Y ⟶ (free A).obj Z) :
    coeff A X Z (f ≫ g) = coeff A X Y f ≫ (coeff A Y Z g) ▷ A.X ≫
      (α_ Z A.X A.X).hom ≫ Z ◁ μ[A.X] := by
  have h : (coeff A Y Z g) ▷ A.X ≫ (α_ Z A.X A.X).hom ≫ Z ◁ μ[A.X] = g.hom.f :=
    by
      rw [coeff_apply, comp_whiskerRight, Category.assoc]
      erw [RightModules.hom_comm A.X g.hom, ← Category.assoc, (rightModuleMonad A.X).right_unit]
      exact Category.id_comp g.hom.f
  rw [h, coeff_apply, coeff_apply, Category.assoc]
  rfl

@[simp] theorem change_comp (u : A ⟶ B)
    (f : (free A).obj X ⟶ (free A).obj Y) (g : (free A).obj Y ⟶ (free A).obj Z) :
    change u (f ≫ g) = change u f ≫ change u g := by
  apply (coeff B X Z).injective
  rw [coeff_change, coeff_comp, coeff_comp, coeff_change, coeff_change]
  simp only [Category.assoc, comp_whiskerRight, ← whiskerLeft_comp, IsMonHom.mul_hom,
    MonoidalCategory.tensorHom_def]
  simp only [whiskerLeft_comp]
  erw [whisker_exchange_assoc, ← associator_naturality_middle_assoc,
    ← associator_naturality_right_assoc, whisker_exchange_assoc]
  rfl

/-- Change scalars in an automorphism of a free module. -/
def changeAut (u : A ⟶ B) (X : C) : Aut ((free A).obj X) →* Aut ((free B).obj X) where
  toFun g := .of ⟨change u g.asIso.hom, change u g.asIso.inv,
    by rw [← change_comp, g.asIso.hom_inv_id, change_id],
    by rw [← change_comp, g.asIso.inv_hom_id, change_id]⟩
  map_one' := Aut.ext (Iso.ext (change_id u X))
  map_mul' g h := Aut.ext (Iso.ext (change_comp u h.asIso.hom g.asIso.hom))

@[simp] theorem changeAut_hom (u : A ⟶ B) (g : Aut ((free A).obj X)) :
    (changeAut u X g).asIso.hom = change u g.asIso.hom := rfl

@[simp] theorem changeAut_id (g : Aut ((free A).obj X)) :
    changeAut (𝟙 A) X g = g :=
  Aut.ext (Iso.ext (change_id_coeff _))

@[simp] theorem changeAut_trans (u : A ⟶ B) (v : B ⟶ R) (g : Aut ((free A).obj X)) :
    changeAut v X (changeAut u X g) = changeAut (u ≫ v) X g :=
  Aut.ext (Iso.ext (change_trans _ _ _))

end CatLib.Supergroup
