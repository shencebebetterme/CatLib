/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-11 14:50:53 +08:00
-/
module

public import CatLib.TensorCategory.Module.BimoduleCategoryEquivalence
public import CatLib.TensorCategory.Module.ModuleEquivalence

/-!
# Inverse bimodule functors

A strong bimodule functor `F : M ⥤ N` which is an equivalence of the
underlying categories has a bimodule inverse. The two inverse lineators
are the usual mates. Interchange follows by applying `F`, moving the
lineators through the counit, and using interchange for `F`.

See Etingof–Gelaki–Nikshych–Ostrik, *Tensor Categories*, §7.2.
-/

@[expose] public section
noncomputable section
namespace CatLib.BimoduleFunctor
open CategoryTheory MonoidalCategory MonoidalOpposite Functor.LaxLeftLinear
open scoped MonoidalLeftAction MonoidalRightAction
attribute [local instance] MonoidalLeftAction.monoidalOppositeLeftAction
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 650000

variable {C D M N : Type*} [Category* C] [Category* D] [Category* M] [Category* N]
    [MonoidalCategory C] [MonoidalCategory D] [MonoidalLeftAction C M] [MonoidalLeftAction C N]
    [MonoidalRightAction D M] [MonoidalRightAction D N]
    [BimoduleCategory C D M] [BimoduleCategory C D N] (T : BimoduleFunctor C D M N)
local notation "F" => T.toFunctor
local notation "R" X:max Y:max => MonoidalRightAction.actionRight X Y

/-- Interchange for a candidate inverse follows from a counit isomorphism
compatible with both module lineators and faithfulness of the original functor. -/
theorem inverse_interchange [(F).Faithful] (G : N ⥤ M)
    [G.LeftLinear C] [G.LeftLinear Dᴹᵒᵖ] (ε : G ⋙ F ≅ 𝟭 N)
    (left : ∀ (X : C) n, μₗ F X (G.obj n) ≫ (F).map (μₗ G X n) ≫ ε.hom.app (X ⊙ₗ n) =
      X ⊴ₗ ε.hom.app n)
    (right : ∀ (Y : D) n, μₗ F (mop Y) (G.obj n) ≫ (F).map (μₗ G (mop Y) n) ≫
      ε.hom.app (n ⊙ᵣ Y) = ε.hom.app n ⊵ᵣ Y)
    (X : C) (n : N) (Y : D) :
    μₗ (R M Y) X (G.obj n) ≫ μₗ G X n ⊵ᵣ Y ≫ μₗ G (mop Y) (X ⊙ₗ n) =
      X ⊴ₗ μₗ G (mop Y) n ≫ μₗ G X (n ⊙ᵣ Y) ≫ G.map (μₗ (R N Y) X n) := by
  apply (F).map_injective
  apply (cancel_mono (ε.hom.app ((X ⊙ₗ n) ⊙ᵣ Y))).mp
  apply (cancel_epi (μₗ F X (G.obj n ⊙ᵣ Y))).mp
  apply (cancel_epi (X ⊴ₗ μₗ F (mop Y) (G.obj n))).mp
  have nat : (F).map (G.map (μₗ (R N Y) X n)) ≫ ε.hom.app ((X ⊙ₗ n) ⊙ᵣ Y) =
      ε.hom.app (X ⊙ₗ (n ⊙ᵣ Y)) ≫ μₗ (R N Y) X n := ε.hom.naturality _
  simp only [(F).map_comp, Category.assoc]
  erw [← reassoc_of% T.interchange, ← μₗ_naturality_right_assoc (F) (mop Y) (μₗ G X n),
    right, nat, ← μₗ_naturality_right_assoc (F) X (μₗ G (mop Y) n), reassoc_of% left]
  erw [← MonoidalRightAction.comp_actionHomLeft ((F).map (μₗ G X n)), ← MonoidalRightAction.comp_actionHomLeft,
    left, ← MonoidalLeftAction.actionHomRight_comp_assoc X ((F).map (μₗ G (mop Y) n)), ← MonoidalLeftAction.actionHomRight_comp_assoc,
    right]
  exact (μₗ_naturality_right (R N Y) X (ε.hom.app n)).symm

variable [T.toFunctor.IsEquivalence]

/-- The underlying left module equivalence. -/
def leftEquivalence : ModuleEquivalence C M N := { T.toModuleFunctor with }

/-- The underlying right module equivalence, written over `Dᴹᵒᵖ`. -/
def rightEquivalence : ModuleEquivalence Dᴹᵒᵖ M N :=
  { T.asRight with isEquivalence := inferInstanceAs T.toFunctor.IsEquivalence }

/-- The inverse with both mate lineators on the same inverse functor. -/
def inverse : BimoduleFunctor C D N M := by
  let L := T.leftEquivalence
  let S := T.rightEquivalence
  let G := (F).asEquivalence.inverse
  letI : G.LeftLinear C := L.inverse.linear
  letI : G.LeftLinear Dᴹᵒᵖ := S.inverse.linear
  refine { toFunctor := G, interchange := T.inverse_interchange G (F).asEquivalence.counitIso ?_ ?_ }
  · intro X n
    have q := L.counitIso.hom.comm X n
    change (μₗ F X (G.obj n) ≫ (F).map (μₗ G X n)) ≫ _ = _ ≫ 𝟙 _ at q
    rw [Category.assoc, Category.comp_id] at q
    exact q
  · intro Y n
    have q := S.counitIso.hom.comm (mop Y) n
    change (μₗ F (mop Y) (G.obj n) ≫ (F).map (μₗ G (mop Y) n)) ≫ _ = _ ≫ 𝟙 _ at q
    rw [Category.assoc, Category.comp_id] at q
    exact q

/-- Upgrade a bimodule functor which is an ordinary equivalence to an
equivalence with bimodule unit and counit. The forward functor is `T`. -/
def asEquivalence : BimoduleCategoryEquivalence C D M N where
  functor := T
  inverse := T.inverse
  unitIso := isoMk (F).asEquivalence.unitIso T.leftEquivalence.unitIso.hom.comm
    T.rightEquivalence.unitIso.hom.comm
  counitIso := isoMk (F).asEquivalence.counitIso T.leftEquivalence.counitIso.hom.comm
    T.rightEquivalence.counitIso.hom.comm

end CatLib.BimoduleFunctor
