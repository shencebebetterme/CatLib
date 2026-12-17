/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-12 00:05:56 +08:00
-/
module

public import CatLib.TensorCategory.Module.BlockMoritaColumn
public import CatLib.TensorCategory.Module.Indecomposable

/-!
# Indecomposability of a column in EGNO 7.17.5

In the column supported on a simple unit summand U, the inverse support
isomorphism X ⟶ X ⊗ U corresponds under rigidity to an epimorphism
Xᘁ ⊗ X ⟶ U whenever X is nonzero. Tensoring by Y exhibits Y as a
quotient of a translate of X.
-/

@[expose] public section
noncomputable section
namespace CatLib.BlockMorita

open CategoryTheory MonoidalCategory MonoidalLeftAction Limits
open scoped CatLib.SerreSubcategory MonoidalLeftAction
set_option backward.isDefEq.respectTransparency false

variable {C : Type*} [Category* C] [Abelian C] [MonoidalCategory C]
    [MonoidalPreadditive C] [RigidCategory C] {U : C} [Simple U] (u : Retract U (𝟙_ C))

/-- A nonzero object in the column evaluates onto the supporting summand. -/
theorem column_evaluation_epi (X : Column u) (hx : ¬ IsZero X) :
    ∃ p : X.objᘁ ⊗ X.obj ⟶ U, Epi p := by
  let e := tensorLeftHomEquiv X.obj X.obj (X.objᘁ) U
  refine ⟨e.symm (columnIso u X).inv, epi_of_nonzero_to_simple ?_⟩
  intro eq
  have h : (columnIso u X).inv = 0 := by
    have zero : e 0 = 0 := by simp [e, tensorLeftHomEquiv]
    exact (e.symm_apply_eq.mp eq).trans zero
  exact hx (IsZero.of_full_of_faithful_of_isZero (column u).ι X
    (IsZero.of_mono_eq_zero (columnIso u X).inv h))

/-- Any object of the column is a quotient of a translate of any nonzero one. -/
theorem column_translate_epi (X Y : Column u) (hx : ¬ IsZero X) :
    ∃ f : (Y.obj ⊗ X.objᘁ) ⊙ₗ X ⟶ Y, Epi f := by
  obtain ⟨p, hp⟩ := column_evaluation_epi u X hx
  let := (tensorLeftAdjunction (ᘁY.obj) Y.obj).isLeftAdjoint
  let a : (Y.obj ⊗ X.objᘁ) ⊗ X.obj ⟶ Y.obj :=
    (α_ _ _ _).hom ≫ (tensorLeft Y.obj).map p ≫ (columnIso u Y).hom
  have ha : Epi a := by unfold a; infer_instance
  let f : (Y.obj ⊗ X.objᘁ) ⊙ₗ X ⟶ Y := (column u).homMk a
  exact ⟨f, (column u).ι.epi_of_epi_map (f := f) ha⟩

/-- Each column of a simple unit summand is indecomposable as a module
category. The assertion about a single column does not require finiteness. -/
theorem column_indecomposable (k : Type*) [Field k] [Linear k C]
    (v : Retract U (𝟙_ C)) : IsIndecomposableModuleCategory k C (Column v) := by
  apply indecomposable_of_translate_hom
  intro X Y hx hy
  obtain ⟨f, hf⟩ := column_translate_epi v X Y hx
  exact ⟨_, f, fun h => hy (IsZero.of_epi_eq_zero f h)⟩

end CatLib.BlockMorita
