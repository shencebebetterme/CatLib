/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-21 23:16:51 +08:00
-/
module

public import CatLib.CategoryTheory.Monoidal.Bimonad.Cross.Coequalizers

/-! # Cancelling the free Hopf adjunction from a composite -/
@[expose] public section
noncomputable section
namespace CatLib.Bimonad.Cross
open CategoryTheory Category Limits
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 650000
universe v
variable {C : Type*} [Category.{v} C]
open MonoidalCategory Functor.OplaxMonoidal
variable {D : Type*} [Category* D] [MonoidalCategory C] [MonoidalCategory D]
    {T : Monad C} [IsBimonad T]
    {L : T.Algebra ⥤ D} {U : D ⥤ T.Algebra} (a : L ⊣ U) [L.OplaxMonoidal]

def leftFamily (M : D) :
    tensorRight (U.obj M) ⋙ L ⟶ L ⋙ tensorRight M where
  app X := Adjunction.left a X M
  naturality X Y f := by
    change L.map (f ▷ U.obj M) ≫ δ L Y _ ≫ L.obj Y ◁ a.counit.app M =
      (δ L X _ ≫ L.obj X ◁ a.counit.app M) ≫ L.map f ▷ M
    erw [← δ_natural_left_assoc,assoc,whisker_exchange]

def rightFamily (M : D) :
    tensorLeft (U.obj M) ⋙ L ⟶ L ⋙ tensorLeft M where
  app X := Adjunction.right a M X
  naturality X Y f := by
    change L.map (U.obj M ◁ f) ≫ δ L _ Y ≫ a.counit.app M ▷ L.obj Y =
      (δ L _ X ≫ a.counit.app M ▷ L.obj X) ≫ M ◁ L.map f
    rw [← δ_natural_right_assoc,assoc,whisker_exchange]
    rfl

theorem cancel_left (t : LeftFusionInvertible T)
    (h : ∀ X M, IsIso (Adjunction.left (T.adj.comp a) X M))
    (p : ∀ X : T.Algebra, PreservesReflexive (tensorRight X))
    (q : ∀ M : D, PreservesReflexive (tensorRight M)) (X : T.Algebra) (M : D) :
    IsIso (Adjunction.left a X M) := by
  let := a.isLeftAdjoint
  have k : PreservesReflexive L := fun _ _ => by infer_instance
  apply iso_of_free (leftFamily a M) (PreservesReflexive.comp (p _) k)
    (PreservesReflexive.comp k (q _)) _ X
  intro Y
  have := (Adjunction.left_iff T Y).mp (t Y) (U.obj M)
  have z := h Y M
  rw [Adjunction.left_comp,isIso_comp_left_iff] at z
  exact z

theorem cancel_right (t : RightFusionInvertible T)
    (h : ∀ M X, IsIso (Adjunction.right (T.adj.comp a) M X))
    (p : ∀ X : T.Algebra, PreservesReflexive (tensorLeft X))
    (q : ∀ M : D, PreservesReflexive (tensorLeft M)) (M : D) (X : T.Algebra) :
    IsIso (Adjunction.right a M X) := by
  let := a.isLeftAdjoint
  have k : PreservesReflexive L := fun _ _ => by infer_instance
  apply iso_of_free (rightFamily a M) (PreservesReflexive.comp (p _) k)
    (PreservesReflexive.comp k (q _)) _ X
  intro Y
  have := (Adjunction.right_iff T Y).mp (fun Z => t Z Y) (U.obj M)
  have z := h M Y
  rw [Adjunction.right_comp,isIso_comp_left_iff] at z
  exact z

end CatLib.Bimonad.Cross
