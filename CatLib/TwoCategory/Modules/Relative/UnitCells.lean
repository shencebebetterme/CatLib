/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-14 22:56:15 +08:00
-/
module

public import CatLib.TwoCategory.Modules.Relative.UnitNaturality

/-! # The unit comparisons are natural in bimodule transformations -/

@[expose] public section
noncomputable section
namespace CatLib.FiniteSemisimpleBimoduleCategory
open CategoryTheory Bicategory
open scoped MonoidalCategory.MonoidalLeftAction MonoidalCategory.MonoidalRightAction
open MonoidalOpposite
open Functor.OplaxLeftLinear
attribute [local instance] MonoidalCategory.MonoidalLeftAction.monoidalOppositeLeftAction
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1500000
set_option quotPrecheck false
universe u
variable {k : Type u} [Field k]
    {C D : Type (u+1)} [Category.{u} C] [Category.{u} D]
    [FusionCategory k C] [FusionCategory k D]
    {M N : FiniteSemisimpleBimoduleCategory.{u+1,u} k C D} {F G : M ⟶ N} (s : F ⟶ G)

theorem regularLeftSquare_over :
    (regularLeftSquare F).Over (regularLeftSquare G) (𝟙 (𝟙 (regular k C))) s s := by
  intro (X : C) m
  change s.hom.hom.app (X ⊙ₗ m) ≫ δₗ G.obj.toFunctor X m =
    δₗ F.obj.toFunctor X m ≫ (𝟙 X ⊙ₗₘ s.hom.hom.app m)
  rw [MonoidalCategory.MonoidalLeftAction.id_actionHom]
  exact (s.hom.asLeft.comm_colineator X m).symm

theorem regularRightSquare_over :
    (regularRightSquare F).Over (regularRightSquare G) s (𝟙 (𝟙 (regular k D))) s := by
  intro m (Y : D)
  change s.hom.hom.app (m ⊙ᵣ Y) ≫ δₗ G.obj.toFunctor (mop Y) m =
    δₗ F.obj.toFunctor (mop Y) m ≫ (s.hom.hom.app m ⊙ᵣₘ 𝟙 Y)
  rw [MonoidalCategory.MonoidalRightAction.actionHom_id]
  exact (s.hom.asRight.comm_colineator (mop Y) m).symm

variable [IsAlgClosed k] [CharZero k]

section Left
local notation "I" => regular k C
local notation "T" => relativeTensor (I) M
local notation "S" => relativeTensor (I) N
local notation "L" => M.relativeLeftUnitor.hom
local notation "K" => N.relativeLeftUnitor.hom

/-- Naturality of the left unitor on 2-cells. -/
theorem relativeLeftUnitorNatural_naturality :
    tensorMap₂ (T) (S) (𝟙 (𝟙 (I))) s ▷ (K) ≫ (relativeLeftUnitorNatural G).hom =
      (relativeLeftUnitorNatural F).hom ≫ (L) ◁ s :=
  TensorSquare.Over.naturality
    ((TensorSquare.tensorMap₂_over (T) (S) (𝟙 (𝟙 (I))) s).changeTarget
      N.relativeLeftUnitorIso N.relativeLeftUnitor_linear)
    ((regularLeftSquare_over s).changeSource M.relativeLeftUnitorIso M.relativeLeftUnitor_linear)
    ((tensorMapSquare (T) (S) _ _).changeTarget_balanced N.relativeLeftUnitorIso
      N.relativeLeftUnitor_linear (TensorSquare.tensorMap_balanced _ _ _ _))
    (TensorSquare.changeSource_balanced M.relativeLeftUnitorIso M.relativeLeftUnitor_linear
      (regularLeftSquare F) (regularLeftSquare_balanced F))
    ((tensorMapSquare (T) (S) _ _).changeTarget_balanced N.relativeLeftUnitorIso
      N.relativeLeftUnitor_linear (TensorSquare.tensorMap_balanced _ _ _ _))
    (TensorSquare.changeSource_balanced M.relativeLeftUnitorIso M.relativeLeftUnitor_linear
      (regularLeftSquare G) (regularLeftSquare_balanced G))
end Left

section Right
local notation "I" => regular k D
local notation "T" => relativeTensor M (I)
local notation "S" => relativeTensor N (I)
local notation "L" => M.relativeRightUnitor.hom
local notation "K" => N.relativeRightUnitor.hom

/-- Naturality of the right unitor on 2-cells. -/
theorem relativeRightUnitorNatural_naturality :
    tensorMap₂ (T) (S) s (𝟙 (𝟙 (I))) ▷ (K) ≫ (relativeRightUnitorNatural G).hom =
      (relativeRightUnitorNatural F).hom ≫ (L) ◁ s :=
  TensorSquare.Over.naturality
    ((TensorSquare.tensorMap₂_over (T) (S) s (𝟙 (𝟙 (I)))).changeTarget
      N.relativeRightUnitorIso N.relativeRightUnitor_linear)
    ((regularRightSquare_over s).changeSource M.relativeRightUnitorIso M.relativeRightUnitor_linear)
    ((tensorMapSquare (T) (S) _ _).changeTarget_balanced N.relativeRightUnitorIso
      N.relativeRightUnitor_linear (TensorSquare.tensorMap_balanced _ _ _ _))
    (TensorSquare.changeSource_balanced M.relativeRightUnitorIso M.relativeRightUnitor_linear
      (regularRightSquare F) (regularRightSquare_balanced F))
    ((tensorMapSquare (T) (S) _ _).changeTarget_balanced N.relativeRightUnitorIso
      N.relativeRightUnitor_linear (TensorSquare.tensorMap_balanced _ _ _ _))
    (TensorSquare.changeSource_balanced M.relativeRightUnitorIso M.relativeRightUnitor_linear
      (regularRightSquare G) (regularRightSquare_balanced G))
end Right

end CatLib.FiniteSemisimpleBimoduleCategory
