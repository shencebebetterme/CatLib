/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-27 14:25:39 +08:00
-/
module

public import CatLib.TensorCategory.Module.ActionConjugation

/-! # The comparison for conjugate central translations preserves crossings

This is a component computation with the lineator of a module equivalence
and those of its unit and counit. It applies equally to the left and right
central actions on bimodule endofunctors.

See Kong–Zheng, *The center functor is fully faithful*, §3, and
quantum-topology R963–R965 (4934c65).
-/

@[expose] public section
noncomputable section
namespace CatLib.ModuleFunctor
open CategoryTheory Category MonoidalCategory MonoidalLeftAction Functor.LaxLeftLinear
open scoped MonoidalLeftAction
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 650000
set_option maxRecDepth 3200
set_option quotPrecheck false
variable {C M N : Type*} [Category* C] [MonoidalCategory C] [Category* M] [Category* N]
    [MonoidalLeftAction C M] [MonoidalLeftAction C N] (T : ModuleEquivalence C M N)
    (Z : Center C)
local notation "E" => T.toFunctor.asEquivalence
local notation "F" => T.toFunctor
local notation "U" => T.inverse.toFunctor
local notation "e" => (E).counitIso.inv.app
local notation "a" => (E).unitIso.inv.app
local notation "c" => (conjugateTranslation T Z).hom.hom.app

theorem conjugateTranslation_cancel_target (m : M) :
    c ((F).obj m) ≫ (F).map (Z.1 ⊴ₗ a m) = μₗ (F) Z.1 m := by
  rw [conjugateTranslation_app, assoc, ← μₗ_naturality_right, ← assoc, ← actionHomRight_comp]
  have t (i : M ≌ N) (x : M) : i.counitIso.inv.app (i.functor.obj x) ≫ i.functor.map (i.unitIso.inv.app x) = 𝟙 _ := by simp
  erw [t (E) m, actionHomRight_id, id_comp]
  rfl

theorem conjugateTranslation_cancel_source (n : N) :
    μₗ (U) Z.1 n ≫ (U).map (c n) ≫ a (Z.1 ⊙ₗ (U).obj n) = 𝟙 _ := by
  have t := T.unitIso.inv.comm Z.1 ((U).obj n)
  change (μₗ (U) Z.1 ((F).obj ((U).obj n)) ≫ (U).map (μₗ (F) Z.1 ((U).obj n))) ≫
    a (Z.1 ⊙ₗ (U).obj n) = Z.1 ⊴ₗ a ((U).obj n) ≫ 𝟙 _ at t
  rw [assoc, comp_id] at t
  rw [conjugateTranslation_app, Functor.map_comp, assoc, ← assoc, ← μₗ_naturality_right, assoc]
  erw [t, ← actionHomRight_comp]
  change Z.1 ⊴ₗ ((E).inverse.map (e n) ≫ a ((E).inverse.obj n)) = 𝟙 _
  simp

/-- The comparison intertwines the crossings with each module endofunctor. -/
theorem conjugateTranslation_crossing (S : ModuleFunctor C M M) (n : N) :
    let m := (U).obj n
    c ((F).obj (S.toFunctor.obj m)) ≫
      (F).map (Z.1 ⊴ₗ a (S.toFunctor.obj m)) ≫ (F).map (μₗ S.toFunctor Z.1 m) =
    μₗ ((congr T T).functor.obj S).toFunctor Z.1 n ≫
      (F).map (S.toFunctor.map ((U).map (c n))) ≫
        (F).map (S.toFunctor.map (a (Z.1 ⊙ₗ m))) := by
  dsimp only
  rw [← assoc, conjugateTranslation_cancel_target]
  change _ = (μₗ (F) Z.1 _ ≫ (F).map
      (μₗ S.toFunctor Z.1 ((U).obj n) ≫ S.toFunctor.map (μₗ (U) Z.1 n))) ≫ _
  rw [assoc, ← Functor.map_comp, ← Functor.map_comp, assoc,
    ← Functor.map_comp, ← Functor.map_comp, conjugateTranslation_cancel_source,
    S.toFunctor.map_id, comp_id]

end CatLib.ModuleFunctor
