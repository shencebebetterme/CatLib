/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-21 14:29:16 +08:00
-/
module

public import Mathlib.Algebra.Homology.DerivedCategory.Ext.MapAdjunction
public import Mathlib.CategoryTheory.Adjunction.FullyFaithful
public import Mathlib.CategoryTheory.Adjunction.Additive

/-! # Transport of extensions under exact adjunctions

The map on Ext induced by a left adjoint is invertible as soon as the unit
is invertible on the second argument. The dual statement uses the counit
on the first argument. Neither comparison requires resolutions.
-/

@[expose] public section
noncomputable section
namespace CategoryTheory
open Abelian Limits

universe w z

namespace Abelian.Ext

variable (k : Type*) [Ring k] {B : Type*} [Category* B] [Abelian B] [Linear k B] [HasExt.{w} B]

/-- Transport of the source of an extension. -/
def congrSource {X Y Z : B} (i : X ≅ Y) (n : ℕ) :
    Ext.{w} X Z n ≃ₗ[k] Ext.{w} Y Z n where
  toFun f := (Ext.mk₀ i.inv).comp f (zero_add n)
  invFun f := (Ext.mk₀ i.hom).comp f (zero_add n)
  left_inv f := by simp [Ext.mk₀_comp_mk₀_assoc]
  right_inv f := by simp [Ext.mk₀_comp_mk₀_assoc]
  map_add' _ _ := Ext.comp_add ..
  map_smul' _ _ := Ext.comp_smul ..

/-- Transport of the target of an extension. -/
def congrTarget {X Y Z : B} (i : Y ≅ Z) (n : ℕ) :
    Ext.{w} X Y n ≃ₗ[k] Ext.{w} X Z n where
  toFun f := f.comp (Ext.mk₀ i.hom) (add_zero n)
  invFun f := f.comp (Ext.mk₀ i.inv) (add_zero n)
  left_inv f := by simp [Ext.comp_assoc_of_second_deg_zero]
  right_inv f := by simp [Ext.comp_assoc_of_second_deg_zero]
  map_add' _ _ := Ext.add_comp ..
  map_smul' _ _ := Ext.smul_comp ..

end Abelian.Ext

variable {C D : Type*} [Category* C] [Category* D] [Abelian C] [Abelian D]
  [HasExt.{w} C] [HasExt.{z} D] {F : C ⥤ D} {G : D ⥤ C}

namespace Adjunction
variable (a : F ⊣ G) [F.Additive] [G.Additive]
  [PreservesFiniteLimits F] [PreservesFiniteColimits F]
  [PreservesFiniteLimits G] [PreservesFiniteColimits G]

/-- On the left, the Ext adjunction takes the map of extensions to pushout
along the unit. -/
theorem extEquiv_mapExactFunctor {X Y : C} {n : ℕ} (e : Ext X Y n) :
    a.extEquiv (e.mapExactFunctor F) = e.comp (Ext.mk₀ (a.unit.app Y)) (add_zero n) := by
  simpa [homEquiv_unit] using
    a.extEquiv_naturality_left e (Ext.mk₀ (𝟙 (F.obj Y))) (add_zero n)

/-- On the right, the inverse Ext adjunction gives pullback along the counit. -/
theorem extEquiv_symm_mapExactFunctor {X Y : D} {n : ℕ} (e : Ext X Y n) :
    a.extEquiv.symm (e.mapExactFunctor G) =
      (Ext.mk₀ (a.counit.app X)).comp e (zero_add n) := by
  simpa [extEquiv_symm_mk₀, homEquiv_counit] using
    a.extEquiv_symm_naturality_right (Ext.mk₀ (𝟙 (G.obj X))) e (zero_add n)

theorem mapExt_bijective_of_isIso_unit (X Y : C) (n : ℕ) [IsIso (a.unit.app Y)] :
    Function.Bijective (F.mapExtAddHom X Y n) := by
  rw [← Function.Bijective.of_comp_iff' (a.extEquiv (X := X) (Y := F.obj Y) (n := n)).bijective]
  simp only [Function.comp_def, Functor.mapExtAddHom_apply, extEquiv_mapExactFunctor]
  exact (Ext.congrTarget ℤ (X := X) (asIso (a.unit.app Y)) n).bijective

theorem mapExt_bijective_of_isIso_counit (X Y : D) (n : ℕ) [IsIso (a.counit.app X)] :
    Function.Bijective (G.mapExtAddHom X Y n) := by
  rw [← Function.Bijective.of_comp_iff' (a.extEquiv (X := G.obj X) (Y := Y) (n := n)).symm.bijective]
  simp only [Function.comp_def, Functor.mapExtAddHom_apply, extEquiv_symm_mapExactFunctor]
  exact (Ext.congrSource ℤ (Z := Y) (asIso (a.counit.app X)).symm n).bijective

end Adjunction

/-- An equivalence acts on ordinary Ext by the canonical map of extensions. -/
def Equivalence.mapExtLinearEquiv (e : C ≌ D) (k : Type*) [CommRing k]
    [Linear k C] [Linear k D] [e.functor.Additive] [e.functor.Linear k] (X Y : C) (n : ℕ) :
    Ext.{w} X Y n ≃ₗ[k] Ext.{z} (e.functor.obj X) (e.functor.obj Y) n :=
  have := e.toAdjunction.right_adjoint_additive
  LinearEquiv.ofBijective (e.functor.mapExtLinearMap k X Y n)
    (e.toAdjunction.mapExt_bijective_of_isIso_unit X Y n)

@[simp] theorem Equivalence.mapExtLinearEquiv_apply (e : C ≌ D) (k : Type*) [CommRing k]
    [Linear k C] [Linear k D] [e.functor.Additive] [e.functor.Linear k] (X Y : C) (n : ℕ)
    (x : Ext.{w} X Y n) :
    e.mapExtLinearEquiv k X Y n x = x.mapExactFunctor e.functor := rfl

end CategoryTheory
