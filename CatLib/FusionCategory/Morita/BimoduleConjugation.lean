/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-27 14:13:02 +08:00
-/
module

public import CatLib.FusionCategory.Morita.BimoduleCenterEquivalence
public import CatLib.TensorCategory.Module.BimoduleConjugation
public import CatLib.TensorCategory.Module.ActionConjugation

/-! # Conjugation preserves the central action on bimodule endofunctors

The left lineator of an equivariant functor is an intertwiner for every
central translation. Compatibility with the other action is the bimodule
interchange. This gives an isomorphism of central actions after conjugation.

See Kong–Zheng, *The center functor is fully faithful*, §3, and
quantum-topology R963–R965 (4934c65).
-/

@[expose] public section
noncomputable section
namespace CatLib.FiniteSemisimpleBimoduleCategory
open CategoryTheory MonoidalCategory MonoidalOpposite MonoidalLeftAction Limits
open Functor.LaxLeftLinear Functor.OplaxLeftLinear Functor.LeftLinear
open scoped MonoidalLeftAction MonoidalRightAction
attribute [local instance] monoidalOppositeLeftAction linearModule
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1700000
set_option maxRecDepth 4800
set_option synthInstance.maxSize 2048
universe u v
variable {k : Type*} [Field k] {C D : Type*} [Category* C] [Category* D]
    [MultifusionCategory k C] [MultifusionCategory k D]
    {M N : FiniteSemisimpleBimoduleCategory k C D}
    (T : BimoduleFunctor C D M.carrier N.carrier)

local notation "R" => MonoidalRightAction.actionRight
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

theorem conjugateCentralObj_app (Z : Center C) (n : N.carrier) :
    (conjugateCentralObj T Z).hom.hom.app n =
      (ModuleFunctor.conjugateTranslation T.leftEquivalence Z).hom.hom.app n := rfl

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

/-- The preceding comparison is natural in the central object. -/
def conjugateCentral :
    N.centralEndofunctor ≅ M.centralEndofunctor ⋙ (reversedEquivalence T.conjugation).functor :=
  NatIso.ofComponents (fun Z => (conjugateCentralObj T Z).mop) (by
    intro Z W f
    apply Quiver.Hom.unmop_inj
    apply BimoduleFunctor.Hom.ext
    ext n
    exact ModuleFunctor.conjugateTranslation_natural T.leftEquivalence f n)

open Functor.LaxMonoidal

theorem fromRelativeCenter_tensor (U V : RelativeCenter M.rightActionDual) (m : M.carrier) :
    (μ M.fromRelativeCenter U V).unmop.hom.app m = 𝟙 _ := by
  let e := M.bimoduleRelativeEquivalence
  let : e.functor.Monoidal := show M.bimoduleCenter.Monoidal from inferInstance
  let := e.inverseMonoidal
  have h := e.functor_map_μ_inverse_comp_counitIso_hom_app_tensor U V
  have r := congrArg (fun f => f.f.unmop.hom.hom.app m) h
  change (μ M.fromRelativeCenter U V).unmop.hom.app m ≫ 𝟙 _ =
    𝟙 _ ≫ 𝟙 _ ≫ U.1.unmop.obj.toFunctor.map (𝟙 _) at r
  simp at r
  exact r

theorem centralEndofunctor_tensor (Z W : Center C) (m : M.carrier) :
    (μ M.centralEndofunctor Z W).unmop.hom.app m = (αₗ Z.1 W.1 m).inv := by
  unfold centralEndofunctor
  simp only [comp_μ]
  let G := DualModuleCategory.centerAction C M.carrier k ⋙ RelativeCenter.restrict M.rightActionDual
  change ((μ M.fromRelativeCenter (G.obj Z) (G.obj W)).unmop.hom.app m ≫ 𝟙 _) ≫
    (αₗ Z.1 W.1 m).inv = _
  erw [fromRelativeCenter_tensor, Category.id_comp, Category.id_comp]

/-- Conjugation respects the tensorators of the left central actions. -/
instance conjugateCentral_monoidal : (conjugateCentral T).hom.IsMonoidal := by
  apply isMonoidal_of_tensor
  intro Z W
  apply Quiver.Hom.unmop_inj
  apply BimoduleFunctor.Hom.ext
  ext n
  let m := T.inverse.toFunctor.obj n
  let b := T.toFunctor.obj (W.1 ⊙ₗ m)
  change (μ N.centralEndofunctor Z W).unmop.hom.app n ≫ (conjugateCentralObj T (Z ⊗ W)).hom.hom.app n =
    (Z.1 ⊴ₗ (conjugateCentralObj T W).hom.hom.app n ≫ (conjugateCentralObj T Z).hom.hom.app b) ≫
    (ModuleFunctor.conjugationTensorIso T.leftEquivalence (ModuleFunctor.centralTranslation W)
      (ModuleFunctor.centralTranslation Z)).hom.hom.app n ≫
      T.toFunctor.map ((μ M.centralEndofunctor Z W).unmop.hom.app m)
  erw [centralEndofunctor_tensor, centralEndofunctor_tensor, conjugateCentralObj_app,
    conjugateCentralObj_app, conjugateCentralObj_app, Category.assoc, ModuleFunctor.conjugationTensorIso_app]
  exact ModuleFunctor.conjugateTranslation_tensor T.leftEquivalence Z W n

end CatLib.FiniteSemisimpleBimoduleCategory
