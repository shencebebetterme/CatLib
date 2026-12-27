/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-27 16:07:41 +08:00
-/
module

public import CatLib.TensorCategory.Module.FiniteBimoduleCentralPair
public import CatLib.TensorCategory.Module.FiniteBimoduleConjugation
public import CatLib.TensorCategory.Module.ActionConjugation

/-! # Intertwining the two central translations

The two lineators of a bimodule equivalence intertwine the two
translations. Their compatibility with the opposite actions is
exactly the interchange requirement.
-/

@[expose] public section
noncomputable section
namespace CatLib.FiniteBimoduleCategory
open CategoryTheory MonoidalCategory MonoidalOpposite MonoidalLeftAction Limits
open Functor.LaxLeftLinear Functor.OplaxLeftLinear Functor.LeftLinear Functor.LaxMonoidal
open scoped MonoidalLeftAction MonoidalRightAction
attribute [local instance] monoidalOppositeLeftAction
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1100000
set_option maxRecDepth 4500
set_option synthInstance.maxSize 3072
variable {k : Type*} [Field k] {C D : Type*} [Category* C] [Category* D]
    [FiniteMultitensorCategory k C] [FiniteMultitensorCategory k D]
    {M N : FiniteBimoduleCategory k C D}
    (T : BimoduleFunctor C D M.carrier N.carrier)

local notation "R" => MonoidalRightAction.actionRight
local notation "K" => conjugate T

/-- The actual bimodule endofunctors underlying the two translations. -/
def centralEndofunctor (M : FiniteBimoduleCategory k C D) :
    Center C ⥤ (BimoduleFunctor C D M.carrier M.carrier)ᴹᵒᵖ :=
  M.centerLeft ⋙ Center.forget M.endCat ⋙ M.endEmbedding

def rightCentralEndofunctor (M : FiniteBimoduleCategory k C D) :
    Center Dᴹᵒᵖ ⥤ (BimoduleFunctor C D M.carrier M.carrier)ᴹᵒᵖ :=
  M.centerRightMop ⋙ Center.forget M.endCat ⋙ M.endEmbedding

theorem centerLeft_tensor (Z W : Center C) (m : M.carrier) :
    (μ M.centerLeft Z W).f.f.unmop.hom.hom.app m = (αₗ Z.1 W.1 m).inv := by
  change 𝟙 _ ≫ _ = _
  rw [Category.id_comp]
  rfl

theorem centerRightMop_tensor (Z W : Center Dᴹᵒᵖ) (m : M.carrier) :
    (μ M.centerRightMop Z W).f.f.unmop.hom.hom.app m = (αₗ Z.1 W.1 m).inv := rfl

theorem centerLeft_crossing (Z : Center C) (S : M.endCat) (m : M.carrier) :
    ((M.centerLeft.obj Z).2.β S).hom.f.unmop.hom.hom.app m =
      μₗ S.1.unmop.obj.toFunctor Z.1 m := rfl

theorem centerRightMop_crossing (Z : Center Dᴹᵒᵖ) (S : M.endCat) (m : M.carrier) :
    ((M.centerRightMop.obj Z).2.β S).hom.f.unmop.hom.hom.app m =
      μₗ (M.endEmbedding.obj S).unmop.toFunctor Z.1 m := rfl

section
local notation "X" Z:max => unmop (M.centralEndofunctor.obj Z)
local notation "Y" Z:max => unmop (N.centralEndofunctor.obj Z)

/-- A bimodule functor intertwines the two actions of a central object. -/
def centralEndofunctorIso (Z : Center C) :
    T.comp (Y Z) ≅ (X Z).comp T := by
  let i := ModuleFunctor.centralTranslationCrossing Z T.toModuleFunctor
  refine BimoduleFunctor.isoMk (ModuleFunctor.forget.mapIso i) i.hom.comm ?_
  intro d m
  change (δₗ (R N.carrier d.unmop) Z.1 (T.toFunctor.obj m) ≫ Z.1 ⊴ₗ μₗ T.toFunctor d m) ≫
      μₗ T.toFunctor Z.1 (m ⊙ᵣ d.unmop) =
    μₗ T.toFunctor Z.1 m ⊵ᵣ d.unmop ≫ μₗ T.toFunctor d (Z.1 ⊙ₗ m) ≫
      T.toFunctor.map (δₗ (R M.carrier d.unmop) Z.1 m)
  apply (cancel_epi (μₗ (R N.carrier d.unmop) Z.1 (T.toFunctor.obj m))).mp
  erw [Category.assoc, μₗ_comp_δₗ_assoc, reassoc_of% T.interchange,
    ← T.toFunctor.map_comp, μₗ_comp_δₗ, T.toFunctor.map_id, Category.comp_id]

variable [T.toFunctor.IsEquivalence]

/-- Compare the left central translations before and after conjugation. -/
def conjugateCentralObj (Z : Center C) : Y Z ≅ T.conjugation.functor.obj (X Z) :=
  T.conjugationIso (centralEndofunctorIso T Z)

end

section
local notation "X" Z:max => unmop (M.rightCentralEndofunctor.obj Z)
local notation "Y" Z:max => unmop (N.rightCentralEndofunctor.obj Z)

/-- The right lineator also intertwines left translation, by the interchange law. -/
def rightCentralEndofunctorIso (Z : Center Dᴹᵒᵖ) :
    T.comp (Y Z) ≅ (X Z).comp T := by
  let i := ModuleFunctor.centralTranslationCrossing Z T.asRight
  refine BimoduleFunctor.isoMk (ModuleFunctor.forget.mapIso i) ?_ i.hom.comm
  intro c m
  exact (Category.assoc _ _ _).trans (T.interchange c m Z.1.unmop)

variable [T.toFunctor.IsEquivalence]

/-- Conjugation carries a right central translation to the one on the target. -/
def conjugateRight (Z : Center Dᴹᵒᵖ) : Y Z ≅ T.conjugation.functor.obj (X Z) :=
  T.conjugationIso (rightCentralEndofunctorIso T Z)

end

variable [T.toFunctor.IsEquivalence]

/-- On each module object the tensorator is that of ordinary conjugation. -/
theorem conjugate_tensor (X Y : M.endCat) (n : N.carrier) :
    (μ (K) X Y).f.unmop.hom.hom.app n =
      (ModuleFunctor.conjugationTensorIso T.leftEquivalence Y.1.unmop.obj
        X.1.unmop.obj).hom.hom.app n := by
  have h := NatTrans.IsMonoidal.tensor (τ := (conjugateComparison T).hom) X Y
  change (μ N.endEmbedding ((K).obj X) ((K).obj Y) ≫ N.endEmbedding.map (μ (K) X Y)) ≫ 𝟙 _ =
    (𝟙 _ ⊗ₘ 𝟙 _) ≫ μ (M.endEmbedding ⋙ (reversedEquivalence T.conjugation).functor) X Y at h
  rw [id_tensorHom_id, Category.id_comp, Category.comp_id, comp_μ] at h
  have w := congrArg (fun f => f.unmop.hom.app n) h
  let m := T.inverse.toFunctor.obj n
  change (𝟙 _ ≫ 𝟙 _) ≫ (μ (K) X Y).f.unmop.hom.hom.app n =
    (ModuleFunctor.conjugationTensorIso T.leftEquivalence Y.1.unmop.obj
      X.1.unmop.obj).hom.hom.app n ≫ T.toFunctor.map ((𝟙 _ ≫ 𝟙 _)) at w
  simp only [Category.id_comp, CategoryTheory.Functor.map_id, Category.comp_id] at w
  exact w.trans (Category.comp_id _)

theorem conjugate_tensor_right (X Y : M.endCat) (n : N.carrier) :
    (μ (K) X Y).f.unmop.hom.hom.app n =
      (ModuleFunctor.conjugationTensorIso T.rightEquivalence
        (M.endEmbedding.obj Y).unmop.asRight
        (M.endEmbedding.obj X).unmop.asRight).hom.hom.app n :=
  conjugate_tensor T X Y n

/-- A bimodule isomorphism between the corresponding actual endofunctors
lifts to the relative center with the same underlying transformation. -/
def liftEndIso (M : FiniteBimoduleCategory k C D) {X Y : M.endCat}
    (i : (M.endEmbedding.obj X).unmop ≅ (M.endEmbedding.obj Y).unmop) : X ≅ Y where
  hom := M.liftBimoduleMap i.hom
  inv := M.liftBimoduleMap i.inv
  hom_inv_id := M.endEmbedding.map_injective (Quiver.Hom.unmop_inj i.hom_inv_id)
  inv_hom_id := M.endEmbedding.map_injective (Quiver.Hom.unmop_inj i.inv_hom_id)

def leftComparisonObj (Z : Center C) :
    (N.centerLeft.obj Z).1 ≅ (K).obj (M.centerLeft.obj Z).1 :=
  N.liftEndIso (conjugateCentralObj T Z)

def rightComparisonObj (Z : Center Dᴹᵒᵖ) :
    (N.centerRightMop.obj Z).1 ≅ (K).obj (M.centerRightMop.obj Z).1 :=
  N.liftEndIso (conjugateRight T Z)

/-- Naturality of the conjugation comparison in the central variable. -/
theorem _root_.CatLib.ModuleFunctor.conjugateTranslation_natural
    {E A B : Type*} [Category* E] [Category* A] [Category* B] [MonoidalCategory E]
    [MonoidalLeftAction E A] [MonoidalLeftAction E B] (P : ModuleEquivalence E A B)
    {Z W : Center E} (f : Z ⟶ W) (n : B) :
    f.f ⊵ₗ n ≫ (ModuleFunctor.conjugateTranslation P W).hom.hom.app n =
      (ModuleFunctor.conjugateTranslation P Z).hom.hom.app n ≫
        P.toFunctor.map (f.f ⊵ₗ P.toFunctor.asEquivalence.inverse.obj n) := by
  rw [ModuleFunctor.conjugateTranslation_app, ModuleFunctor.conjugateTranslation_app, Category.assoc,
    ← μₗ_naturality_left, ← action_exchange_assoc]
  rfl

end CatLib.FiniteBimoduleCategory
