/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-11 15:47:20 +08:00
-/
module

public import CatLib.FusionCategory.Grading.MarkedModel
public import CatLib.CategoryTheory.Monoidal.LaxTensorLift

/-! # Equivalence with the marked neutral component

A marking `ι : B ⥤ C` corestricts to a linear tensor equivalence
`B ≌ C₁` whose composite with the component inclusion is `ι`.
The corestriction uses the original maps and tensorators.
-/

@[expose] public section
noncomputable section
namespace CatLib.FusionGrading.Model.Marking
open CategoryTheory MonoidalCategory Functor.LaxMonoidal
open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000
universe u
variable {k G : Type u} [Field k] [IsAlgClosed k] [Group G]
    {B : Type (u+1)} [Category.{u} B] [FusionCategory k B]
    {X : Model k G} (j : X.Marking B)

local notation "P" => X.grading.component k X.category.carrier 1

/-- Every object of the marked category maps to degree `1`. -/
theorem neutral (Y : B) : (P) (j.functor.obj Y) :=
  (j.image _).mp ⟨Y, ⟨Iso.refl _⟩⟩

/-- Restrict the codomain of the marking to the neutral component `C₁`. -/
def lift : B ⥤ X.grading.Component 1 := (P).lift j.functor j.neutral

instance : j.lift.IsEquivalence where
  full := by unfold lift; infer_instance
  faithful := by unfold lift; infer_instance
  essSurj := ⟨fun Y => by
    obtain ⟨V,⟨e⟩⟩ := (j.image Y.obj).mpr Y.property
    exact ⟨V,⟨ObjectProperty.isoMk _ e⟩⟩⟩

/-- Corestricting a marking gives the promised equivalence `B ≌ C₁`. -/
def equivalence : B ≌ X.grading.Component 1 := j.lift.asEquivalence

@[simp] theorem equivalence_obj (Y : B) :
    (j.equivalence.functor.obj Y).obj = j.functor.obj Y := rfl

@[simp] theorem equivalence_map {Y Z : B} (f : Y ⟶ Z) :
    (j.equivalence.functor.map f).hom = j.functor.map f := rfl

instance : j.equivalence.functor.Additive :=
  ⟨fun {_ _ _ _} => ObjectProperty.hom_ext _ j.functor.map_add⟩

instance : j.equivalence.functor.Linear k :=
  ⟨fun f c => ObjectProperty.hom_ext _ (j.functor.map_smul c f)⟩

instance : j.equivalence.functor.Monoidal := monoidalLift (P) j.functor j.neutral

/-- The composite `B ⥤ C₁ ⥤ C` agrees with the marking on all objects and maps. -/
def inclusionIso : j.equivalence.functor ⋙ (P).ι ≅ j.functor := Iso.refl _

instance : j.inclusionIso.hom.IsMonoidal where
  unit := by
    change (𝟙 _ ≫ ε j.functor) ≫ 𝟙 _ = _
    simp
  tensor Y Z := by
    change (𝟙 _ ≫ μ j.functor Y Z) ≫ 𝟙 _ = (𝟙 _ ⊗ₘ 𝟙 _) ≫ μ j.functor Y Z
    simp

end CatLib.FusionGrading.Model.Marking
