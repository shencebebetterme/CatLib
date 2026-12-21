/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-21 23:17:44 +08:00
-/
module

public import CatLib.CategoryTheory.Monoidal.Bimonad.Cross.MonoidalMate
public import CatLib.CategoryTheory.Monoidal.Bimonad.HopfAdjunction

/-! # Transporting Hopf operators across a monoidal comparison -/
@[expose] public section
noncomputable section
namespace CatLib.Bimonad.Cross
open CategoryTheory Category
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 650000
universe v
variable {C : Type*} [Category.{v} C]
variable {D E : Type*} [Category.{v} D] [Category.{v} E]
    {F : C ⥤ D} {U : D ⥤ C} {G : C ⥤ E} {V : E ⥤ C}
    (a : F ⊣ U) (b : G ⊣ V) (K : D ⥤ E) (i : U ≅ K ⋙ V)
open MonoidalCategory Functor.LaxMonoidal Functor.OplaxMonoidal Functor.Monoidal
variable [MonoidalCategory C] [MonoidalCategory D] [MonoidalCategory E]
  [F.OplaxMonoidal] [U.Monoidal] [a.IsMonoidal]
  [G.OplaxMonoidal] [V.Monoidal] [b.IsMonoidal]
  [K.Monoidal] [i.hom.IsMonoidal]

theorem mate_left (X : C) (M : D) :
    mate a b K i (X ⊗ U.obj M) ≫ K.map (Adjunction.left a X M) =
      G.map (X ◁ i.hom.app M) ≫ Adjunction.left b X (K.obj M) ≫
      mate a b K i X ▷ K.obj M ≫ μ K _ _ := by
  rw [Adjunction.left,Adjunction.left,K.map_comp,← assoc,mate_tensor,assoc,assoc,
    ← μ_natural_right,← assoc (mate _ _ _ _ X ⊗ₘ _),tensorHom_comp_whiskerLeft,
    mate_counit]
  erw [assoc,← δ_natural_right_assoc,← whiskerLeft_comp_assoc,tensorHom_def',assoc]

theorem mate_right (M : D) (X : C) :
    mate a b K i (U.obj M ⊗ X) ≫ K.map (Adjunction.right a M X) =
      G.map (i.hom.app M ▷ X) ≫ Adjunction.right b (K.obj M) X ≫
      K.obj M ◁ mate a b K i X ≫ μ K _ _ := by
  rw [Adjunction.right,Adjunction.right,K.map_comp,← assoc,mate_tensor,assoc,assoc,
    ← μ_natural_left,← assoc (mate _ _ _ _ _ ⊗ₘ _),tensorHom_comp_whiskerRight,
    mate_counit]
  erw [assoc,← δ_natural_left_assoc,← comp_whiskerRight_assoc,MonoidalCategory.tensorHom_def,assoc]
  rfl

variable [K.IsEquivalence]
include K i

theorem transfer_left (h : ∀ X M, IsIso (Adjunction.left b X M)) (X : C) (M : D) :
    IsIso (Adjunction.left a X M) := by
  rw [← isIso_iff_of_reflects_iso _ K,← isIso_comp_left_iff (mate a b K i (X ⊗ U.obj M)),
    mate_left]
  infer_instance

theorem transfer_right (h : ∀ M X, IsIso (Adjunction.right b M X)) (M : D) (X : C) :
    IsIso (Adjunction.right a M X) := by
  rw [← isIso_iff_of_reflects_iso _ K,← isIso_comp_left_iff (mate a b K i (U.obj M ⊗ X)),
    mate_right]
  infer_instance

end CatLib.Bimonad.Cross
