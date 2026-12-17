/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-12 23:35:08 +08:00
-/
module

public import CatLib.CategoryTheory.Linear.FiniteCopower
public import Mathlib.LinearAlgebra.TensorProduct.Basic

/-!
# The copower formula in the first general correction to EGNO

For a finite free module V we construct V ⊗ − as a linear endofunctor.
A map into V ⊗ X is a tensor in V ⊗ Hom(Y,X). Its coordinates are the
composites with the projections of the copower. No finiteness of Hom is needed.
-/

@[expose] public section
noncomputable section
namespace CatLib.FiniteCopower

open CategoryTheory Limits TensorProduct
set_option backward.isDefEq.respectTransparency false
variable (k : Type*) [CommRing k] [StrongRankCondition k]
    (V : Type*) [AddCommGroup V] [Module k V] [Module.Free k V] [Module.Finite k V]
    {C : Type*} [Category* C] [Preadditive C] [Linear k C] [HasFiniteBiproducts C]

/-- Tensoring on the left by the fixed finite free module V. -/
def functor (C : Type*) [Category* C] [Preadditive C] [Linear k C] [HasFiniteBiproducts C] :
    C ⥤ C where
  obj X := obj k V X
  map {X Y} f := desc k ((Linear.leftComp k _ f).comp (ι k V Y))
  map_id X := hom_ext k fun v => by simp [ι_desc]
  map_comp f g := hom_ext k fun v => by simp [ι_desc, ι_desc_assoc]

@[reassoc] theorem ι_functor_map {X Y : C} (f : X ⟶ Y) (v : V) :
    ι k V X v ≫ (functor k V C).map f = f ≫ ι k V Y v :=
  ι_desc k _ v

instance : (functor k V C).Additive where
  map_add := hom_ext k fun v => by simp [ι_functor_map, Preadditive.comp_add, Preadditive.add_comp]

instance : (functor k V C).Linear k where
  map_smul := fun _ _ => hom_ext k fun v => by simp [ι_functor_map]

variable (Y X : C)
local notation "b" => Module.finBasis k V

/-- The canonical map from pure tensors to columns. -/
def columnMap : V ⊗[k] (Y ⟶ X) →ₗ[k] (Y ⟶ obj k V X) :=
  TensorProduct.lift ((Linear.comp (S := k) Y X _).flip.comp (ι k V X))

@[simp] theorem columnMap_tmul (v : V) (f : Y ⟶ X) :
    columnMap k V Y X (v ⊗ₜ[k] f) = f ≫ ι k V X v := rfl

/-- Read off the components with respect to a basis. -/
def coordinates (f : Y ⟶ obj k V X) : V ⊗[k] (Y ⟶ X) :=
  ∑ i, (b) i ⊗ₜ[k] (f ≫ π k V X ((b).coord i))

theorem coordinates_columnMap (z : V ⊗[k] (Y ⟶ X)) :
    coordinates k V Y X (columnMap k V Y X z) = z := by
  induction z using TensorProduct.inductionOn with
  | tmul v f =>
    simp only [coordinates, columnMap_tmul, Category.assoc, pair, Linear.comp_smul,
      Category.comp_id, Module.Basis.coord_apply, ← TensorProduct.smul_tmul]
    rw [← TensorProduct.sum_tmul, (b).sum_repr]
  | add x y hx hy =>
    unfold coordinates at *
    rw [map_add]
    simp only [Preadditive.add_comp, TensorProduct.tmul_add, Finset.sum_add_distrib, hx, hy]

/-- The correcting sheet's Yoneda formula for maps into the copower. -/
def tensorHomEquiv : V ⊗[k] (Y ⟶ X) ≃ₗ[k] (Y ⟶ obj k V X) where
  __ := columnMap k V Y X
  invFun := coordinates k V Y X
  left_inv := coordinates_columnMap k V Y X
  right_inv f := by
    change columnMap k V Y X (coordinates k V Y X f) = f
    simp only [coordinates, map_sum, columnMap_tmul, Category.assoc]
    rw [← Preadditive.comp_sum, total, Category.comp_id]

@[simp] theorem tensorHomEquiv_tmul (v : V) (f : Y ⟶ X) :
    tensorHomEquiv k V Y X (v ⊗ₜ[k] f) = f ≫ ι k V X v := rfl

/-- Naturality in the test object and in the object being tensored. -/
theorem tensorHomEquiv_naturality {Y' X' : C} (g : Y' ⟶ Y) (h : X ⟶ X')
    (z : V ⊗[k] (Y ⟶ X)) :
    tensorHomEquiv k V Y' X'
      (((Linear.rightComp k Y' h).comp (Linear.leftComp k X g)).lTensor V z) =
      g ≫ tensorHomEquiv k V Y X z ≫ (functor k V C).map h := by
  induction z using TensorProduct.inductionOn with
  | tmul v f => simp [ι_functor_map]
  | add x y hx hy => simp only [map_add, hx, hy, Preadditive.comp_add, Preadditive.add_comp]

end CatLib.FiniteCopower
