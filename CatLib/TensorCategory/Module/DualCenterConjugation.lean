/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-29 11:38:29 +08:00
-/
module

public import CatLib.CategoryTheory.Monoidal.CenterComparison
public import CatLib.TensorCategory.Module.ConjugationCrossing

/-! # Conjugation of central translations as central objects

Conjugation by a module equivalence respects the crossing with every
module endofunctor.  This refines the comparison on the underlying functors.

See Kong–Zheng, *The center functor is fully faithful*, §3, and
quantum-topology R965 (4934c65).
-/

@[expose] public section
noncomputable section
namespace CatLib.ModuleFunctor
open CategoryTheory MonoidalCategory MonoidalLeftAction MonoidalOpposite Limits
open Functor.LaxLeftLinear Functor.LeftLinear DualModuleCategory FusionCenter
open scoped MonoidalLeftAction
set_option maxHeartbeats 1500000
set_option maxRecDepth 4096
set_option backward.isDefEq.respectTransparency false

variable {C M N : Type*} [Category* C] [MonoidalCategory C] [Category* M] [Category* N]
    [MonoidalLeftAction C M] [MonoidalLeftAction C N] (T : ModuleEquivalence C M N)
    (k : Type*) [Field k] [Abelian M] [Linear k M] [Abelian N] [Linear k N]
    [∀ X : C, (actionLeft M X).Linear k] [∀ X : C, (actionLeft N X).Linear k]
    [∀ X : C, PreservesFiniteColimits (actionLeft M X)]
    [∀ X : C, PreservesFiniteColimits (actionLeft N X)] [T.toFunctor.Linear k]
local notation "J" => centerAction C M k
local notation "L" => centerAction C N k
local notation "B" => CategoryTheory.Equivalence.functor (ModuleEquivalence.dualEquivalence k T)

/-- Conjugation of module endofunctors identifies the central translations,
including their half-braidings. -/
theorem conjugate_centerAction : MonoidallyIsomorphic (L) ((J) ⋙ mapEquivalence (B)) := by
  apply compareOver (B) (J) (L) (conjugateActionIso T k)
  · intro Z Y
    have eq := NatTrans.IsMonoidal.tensor (τ := (conjugateActionIso T k).hom) Z Y
    change (𝟙 _ ≫ (Functor.LaxMonoidal.μ (L) Z Y).f) ≫ _ =
      _ ≫ _ ≫ (B).map (𝟙 _ ≫ (Functor.LaxMonoidal.μ (J) Z Y).f) at eq
    rw [Category.id_comp, Category.id_comp] at eq
    exact eq
  intro Z S
  apply Quiver.Hom.unmop_inj
  apply ObjectProperty.hom_ext
  apply ModuleFunctor.Hom.ext
  ext n
  let m := T.toFunctor.asEquivalence.inverse.obj n
  change (conjugateTranslation T Z).hom.hom.app (T.toFunctor.obj (S.unmop.obj.toFunctor.obj m)) ≫
      (conjugationTensorIso T S.unmop.obj (centralTranslation Z)).hom.hom.app n ≫
      T.toFunctor.map (μₗ S.unmop.obj.toFunctor Z.1 m) =
    μₗ ((congr T T).functor.obj S.unmop.obj).toFunctor Z.1 n ≫
      T.toFunctor.map (S.unmop.obj.toFunctor.map (T.toFunctor.asEquivalence.inverse.map
        ((conjugateTranslation T Z).hom.hom.app n))) ≫
      (conjugationTensorIso T (centralTranslation Z) S.unmop.obj).hom.hom.app n
  rw [conjugationTensorIso_app, conjugationTensorIso_app]
  exact conjugateTranslation_crossing T Z S.unmop.obj n

end CatLib.ModuleFunctor
