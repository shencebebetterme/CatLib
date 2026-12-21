/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-21 22:58:17 +08:00
-/
module

public import CatLib.CategoryTheory.Monoidal.Bimonad.Induced.Canonical

/-! # Strong monoidality for the canonical cotensor product -/
@[expose] public section
noncomputable section
namespace CatLib.Bimonad.Exactness
open CategoryTheory MonoidalCategory Category Functor.OplaxMonoidal Limits
open Induced
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 850000
universe v
variable {C : Type*} [Category.{v} C] [MonoidalCategory C]
  {D : Type*} [Category.{v} D] [MonoidalCategory D]
  {F : C ⥤ D} {U : D ⥤ C}
variable (a : F ⊣ U) [F.OplaxMonoidal] [U.Monoidal] [a.IsMonoidal] (p : B a)
local notation "H" => F.obj (𝟙_ C)
attribute [local instance] coalgebra
open LaxCentralCoalgebra
local notation "J" => Equivalence.functor (K a)
variable [∀ X, IsIso (u a X)] [(Comonad.comparison a).IsEquivalence]

local notation "S" => chosen a p

@[instance_reducible] def oplax :
    letI := (S).monoidal
    (J).OplaxMonoidal := by
  let := (S).monoidal
  exact {
    «η» := unitMap a
    δ := split a p
    δ_natural_left := by
      intro X Y f Z
      apply (S).ext
      change ((split a p X Z).f ≫ ((S).map ((J).map f) (𝟙 _)).f) ≫ _ =
        (F.map (f ▷ Z) ≫ (split a p Y Z).f) ≫ _
      rw [assoc,(S).wr,split_i_assoc,assoc,split_i]
      exact δ_natural_left F f Z
    δ_natural_right := by
      intro X Y Z f
      apply (S).ext
      change ((split a p Z X).f ≫ ((S).map (𝟙 _) ((J).map f)).f) ≫ _ =
        (F.map (Z ◁ f) ≫ (split a p Z Y).f) ≫ _
      rw [assoc,(S).wl,split_i_assoc,assoc,split_i]
      exact δ_natural_right F Z f
    oplax_associativity := by
      intro X Y Z
      apply (S).ext
      rw [← cancel_mono (((J).obj X).A ◁ (S).i ((J).obj Y) ((J).obj Z))]
      simp only [Comonad.Coalgebra.comp_f,assoc]
      erw [(S).assoc_i,(S).wr_assoc,split_i_assoc,← comp_whiskerRight_assoc,split_i,
        (S).wl_assoc,split_i_assoc,← whiskerLeft_comp,split_i]
      exact associativity F X Y Z
    oplax_left_unitality := by
      intro X
      apply (S).ext
      change ((S).leftInv ((J).obj X)).f ≫ _ = (F.map (λ_ X).inv ≫ (split a p _ _).f ≫
        ((S).map (unitMap a) (𝟙 ((J).obj X))).f) ≫ _
      erw [(S).leftInv_i,assoc,assoc,(S).wr,split_i_assoc]
      change ((J).obj X).a = F.map (λ_ X).inv ≫ δ F _ _ ≫ 𝟙 H ▷ F.obj X
      rw [K_co,id_whiskerRight,comp_id]
      rfl
    oplax_right_unitality := by
      intro X
      apply (S).ext
      change ((S).rightInv ((J).obj X)).f ≫ _ = (F.map (ρ_ X).inv ≫ (split a p _ _).f ≫
        ((S).map (𝟙 ((J).obj X)) (unitMap a)).f) ≫ _
      erw [(S).rightInv_i,assoc,assoc,(S).wl,split_i_assoc]
      change (central a).rightCoaction ((J).obj X) =
        F.map (ρ_ X).inv ≫ δ F _ _ ≫ F.obj X ◁ 𝟙 H
      rw [K_right,whiskerLeft_id,comp_id]
      rfl }

@[instance_reducible] def monoidal :
    letI := (S).monoidal
    (J).Monoidal := by
  let := (S).monoidal
  let := oplax a p
  have : IsIso (η (J)) := unitMap_iso a
  have : ∀ X Y, IsIso (δ (J) X Y) := split_iso a p
  exact Functor.Monoidal.ofOplaxMonoidal (J)

end CatLib.Bimonad.Exactness
