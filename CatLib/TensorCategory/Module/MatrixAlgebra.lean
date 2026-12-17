/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-12 23:02:10 +08:00
-/
module

public import CatLib.TensorCategory.Module.GeneratorCriteria
public import CatLib.TensorCategory.Module.InternalHomDuality
public import CatLib.TensorCategory.TensorStructure
public import CatLib.TensorCategory.Module.ModuleEquivalence
public import CatLib.TensorCategory.Module.ModuleEquivalenceComposition
public import Mathlib.CategoryTheory.Adjunction.Unique

/-! # Modules over an internal matrix algebra (EGNO 7.8.4, 7.8.11 and 7.10.2)

The canonical algebra on `X ⊗ Xᘁ` is the internal endomorphism algebra
for the regular action. The corrected examples require a generator.
When the tensor unit is simple this amounts to excluding the zero object.
-/

@[expose] public section
noncomputable section
namespace CatLib.ModuleInternalHom

open CategoryTheory MonoidalCategory Limits

variable {C : Type*} [Category* C] [MonoidalCategory C] [RightRigidCategory C]

/-- The internal matrix algebra of an object in the regular module category. -/
abbrev matrixAlgebra (X : C) : Mon C := endAlgebra (regular X X)

/-- EGNO 7.8.11. For a generator of the regular action, the functor
`Y ↦ Y ⊗ Xᘁ` is a module equivalence onto right modules over `X ⊗ Xᘁ`. -/
def matrixModuleEquivalence [Abelian C] (X : C)
    (gen : ∀ Y : C, ∃ (Z : C) (f : Z ⊗ X ⟶ Y), Epi f) :
    ModuleEquivalence C C (RightModules (matrixAlgebra X).X) := by
  let := (tensorRightAdjunction (Xᘁ : C) ((Xᘁ : C)ᘁ)).isLeftAdjoint
  let e : tensorRight (Xᘁ : C) ≅ functor (fun Y => regular X Y) :=
    Adjunction.rightAdjointUniq (tensorRightAdjunction X (Xᘁ)) (actionAdjunction (fun Y => regular X Y))
  let := preservesFiniteColimits_of_natIso e
  exact reconstructionOfGenerator (fun Y => regular X Y) gen

theorem matrixModuleEquivalence_obj [Abelian C] (X : C)
    (gen : ∀ Y : C, ∃ (Z : C) (f : Z ⊗ X ⟶ Y), Epi f) (Y : C) :
    ((matrixModuleEquivalence X gen).toFunctor.obj Y).A = Y ⊗ Xᘁ := rfl

/-- The hypothesis in the corrected examples follows from nonvanishing
when the tensor unit is simple. Evaluation onto the unit is epic, so
tensoring it with `Y` gives the required quotient. -/
theorem regularGenerator_iff [LeftRigidCategory C] [Abelian C] [MonoidalPreadditive C] [Simple (𝟙_ C)] (X : C) :
    (∀ Y : C, ∃ (Z : C) (f : Z ⊗ X ⟶ Y), Epi f) ↔ ¬ IsZero X := by
  constructor
  · intro h hx
    obtain ⟨Z, f, hf⟩ := h (𝟙_ C)
    have hz : IsZero (Z ⊗ X) := (tensorLeft Z).map_isZero hx
    exact id_nonzero (𝟙_ C) ((cancel_epi f).mp (hz.eq_of_src _ _))
  · intro hx Y
    have := (coevaluation_mono_evaluation_epi X (Xᘁ)
      (fun h => hx ((IsZero.iff_id_eq_zero X).2 h))).2
    let := (tensorLeftAdjunction (ᘁY : C) Y).isLeftAdjoint
    have : Epi (Y ◁ ε_ X (Xᘁ)) := (tensorLeft Y).map_epi _
    refine ⟨Y ⊗ Xᘁ, (α_ Y (Xᘁ) X).hom ≫ Y ◁ ε_ X (Xᘁ) ≫ (ρ_ Y).hom, ?_⟩
    infer_instance

/-- EGNO 7.8.18, forward direction. Any two generators give Morita
equivalent internal matrix algebras, with no simple unit assumption. -/
def matrixMoritaEquivalence [Abelian C] (X Y : C)
    (gx : ∀ V : C, ∃ (Z : C) (f : Z ⊗ X ⟶ V), Epi f)
    (gy : ∀ V : C, ∃ (Z : C) (f : Z ⊗ Y ⟶ V), Epi f) :
    ModuleEquivalence C (RightModules (matrixAlgebra X).X) (RightModules (matrixAlgebra Y).X) :=
  (matrixModuleEquivalence X gx).inverse.trans (matrixModuleEquivalence Y gy)

end CatLib.ModuleInternalHom

namespace CatLib.ModuleEquivalence

open CategoryTheory MonoidalCategory MonoidalLeftAction Functor.LaxLeftLinear
open scoped MonoidalLeftAction
variable {C M N : Type*} [Category* C] [MonoidalCategory C] [Category* M] [Category* N]
    [MonoidalLeftAction C M] [MonoidalLeftAction C N]

/-- Exactness can be tested after a module equivalence. -/
theorem exact_of_target (F : ModuleEquivalence C M N) (h : IsExactModuleAction C N) :
    IsExactModuleAction C M := by
  intro P hp m
  apply (F.toFunctor.asEquivalence.map_projective_iff _).mp
  exact Projective.of_iso (asIso (μₗ F.toFunctor P m)) (h P hp (F.toFunctor.obj m))

/-- After EGNO 7.8.20. Taking right-module categories gives invariance
of exactness of algebra objects under Morita equivalence. -/
theorem exact_iff (F : ModuleEquivalence C M N) :
    IsExactModuleAction C M ↔ IsExactModuleAction C N :=
  ⟨F.inverse.exact_of_target, F.exact_of_target⟩

end CatLib.ModuleEquivalence
