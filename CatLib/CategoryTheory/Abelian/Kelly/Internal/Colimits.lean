/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-25 15:49:48 +08:00
-/
module

public import CatLib.CategoryTheory.Abelian.Kelly.Restriction
public import Mathlib.CategoryTheory.Linear.FunctorCategory
public import Mathlib.CategoryTheory.Limits.FullSubcategory
public import Mathlib.CategoryTheory.Limits.Preserves.FunctorCategory
public import Mathlib.CategoryTheory.Adjunction.Limits


/-! # Pointwise colimits of right exact linear functors
-/

@[expose] public section
noncomputable section
namespace CatLib.Kelly.Internal
open CategoryTheory Category Limits Opposite
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 500000

universe u v w v₁ v₂ v₃ u₁ u₂ u₃
variable (k : Type u) [CommRing k]
  (C : Type u₁) (D : Type u₂) (E : Type u₃)
  [Category.{v₁} C] [Category.{v₂} D] [Category.{v₃} E]
  [Preadditive C] [Preadditive D] [Preadditive E]
  [Linear k C] [Linear k D] [Linear k E]

section
variable {k C D} {J : Type v} [Category.{w} J] [HasColimitsOfShape J D]
  (F : J ⥤ C ⥤ D)

omit [Preadditive C] [Preadditive D] in
theorem preserves (h : ∀ j, PreservesFiniteColimits (F.obj j)) :
    PreservesFiniteColimits (colimit F) := by
  have : PreservesFiniteColimits F.flip :=
    preservesFiniteColimits_of_evaluation _ fun j =>
      inferInstanceAs (PreservesFiniteColimits (F.obj j))
  exact preservesFiniteColimits_of_natIso (colimitIsoFlipCompColim F).symm

theorem linear (h : ∀ j, (F.obj j).Linear k) : (colimit F).Linear k where
  map_smul {X Y} f a := by
    apply (isColimitOfPreserves ((evaluation _ _).obj X) (colimit.isColimit F)).hom_ext
    intro j
    change (colimit.ι F j).app X ≫ (colimit F).map (a • f) =
      (colimit.ι F j).app X ≫ (a • (colimit F).map f)
    rw [← (colimit.ι F j).naturality, (F.obj j).map_smul, Linear.smul_comp,
      Linear.comp_smul,(colimit.ι F j).naturality]

instance : (rightExact k C D).IsClosedUnderColimitsOfShape J where
  colimitsOfShape_le G := by
    rintro ⟨p⟩
    exact ofIso ((colimit.isColimit p.diag).coconePointUniqueUpToIso p.isColimit)
      ⟨preserves p.diag (fun j => (p.prop_diag_obj j).1),
       linear p.diag (fun j => (p.prop_diag_obj j).2)⟩
end

instance [HasFiniteColimits D] : HasFiniteColimits (Rex k C D) :=
  ⟨fun _ _ _ => inferInstance⟩

instance [HasFiniteColimits D] : PreservesFiniteColimits (rightExact k C D).ι :=
  ⟨fun _ _ _ => inferInstance⟩

/-- Evaluation on the right exact functor category. -/
def ev (X : C) : Rex k C D ⥤ D := (rightExact k C D).ι ⋙ (evaluation _ _).obj X

instance (X : C) : (ev k C D X).Linear k := ⟨fun _ _ => rfl⟩

instance (X : C) [HasFiniteColimits D] : PreservesFiniteColimits (ev k C D X) := by
  unfold ev
  exact ⟨fun _ _ _ => inferInstance⟩

end CatLib.Kelly.Internal
