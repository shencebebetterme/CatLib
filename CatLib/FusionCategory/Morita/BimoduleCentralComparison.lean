/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-27 14:28:11 +08:00
-/
module

public import CatLib.CategoryTheory.Monoidal.CenterComparison
public import CatLib.FusionCategory.Morita.BimoduleCentralPair
public import CatLib.TensorCategory.Module.ConjugationCrossing

/-! # Invariance of the two center actions under bimodule equivalences

The monoidal comparisons of central translations lift to comparisons in
the centers. The only extra checks are the two lineator squares for the
same conjugation equivalence.

See Kong–Zheng, *The center functor is fully faithful*, §3, and
quantum-topology R963–R965 (4934c65).
-/

@[expose] public section
noncomputable section
namespace CatLib.FiniteSemisimpleBimoduleCategory
open CategoryTheory MonoidalCategory MonoidalOpposite MonoidalLeftAction Limits
open Functor.LaxLeftLinear Functor.LaxMonoidal FusionCenter
attribute [local instance] monoidalOppositeLeftAction linearModule
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 650000
set_option maxRecDepth 4600
set_option synthInstance.maxSize 4096
variable {k : Type*} [Field k] {C D : Type*} [Category* C] [Category* D]
    [MultifusionCategory k C] [MultifusionCategory k D] {M N : FiniteSemisimpleBimoduleCategory k C D}

theorem centerLeft_tensor (Z W : Center C) :
    (μ M.centerLeft Z W).f = μ M.centralEndofunctor Z W := by
  let G := DualModuleCategory.centerAction C M.carrier k
  let J := RelativeCenter.restrict M.rightActionDual
  change ((𝟙 _ ≫ μ M.fromRelativeCenter (J.obj (G.obj Z)) (J.obj (G.obj W))) ≫
    M.fromRelativeCenter.map (μ J (G.obj Z) (G.obj W))) ≫
    M.fromRelativeCenter.map (J.map (μ G Z W)) = _
  rw [Category.id_comp]
  rfl

theorem centerRightMop_tensor (Z W : Center Dᴹᵒᵖ) :
    (μ M.centerRightMop Z W).f = μ M.rightCentralEndofunctor Z W := by
  let G := RelativeCenter.push M.rightActionDual
  change (𝟙 _ ≫ μ M.fromRelativeCenter (G.obj Z) (G.obj W)) ≫
    M.fromRelativeCenter.map (μ G Z W) = _
  rw [Category.id_comp]
  rfl

variable (T : BimoduleFunctor C D M.carrier N.carrier) [T.toFunctor.IsEquivalence]
local notation "K" => CategoryTheory.Equivalence.functor (reversedEquivalence T.conjugation)

/-- The left central action is carried to that on the target by the equivalence of centers. -/
theorem centerLeft_compare :
    MonoidallyIsomorphic N.centerLeft (M.centerLeft ⋙ mapEquivalence (K)) := by
  apply compareOver (K) M.centerLeft N.centerLeft (conjugateCentral T)
  · intro Z W
    rw [centerLeft_tensor, centerLeft_tensor]
    exact NatTrans.IsMonoidal.tensor (τ := (conjugateCentral T).hom) Z W
  intro Z S
  apply Quiver.Hom.unmop_inj
  apply BimoduleFunctor.Hom.ext
  ext n
  let m := T.inverse.toFunctor.obj n
  change (conjugateCentralObj T Z).hom.hom.app (T.toFunctor.obj (S.unmop.toFunctor.obj m)) ≫
      (ModuleFunctor.conjugationTensorIso T.leftEquivalence S.unmop.toModuleFunctor
        (ModuleFunctor.centralTranslation Z)).hom.hom.app n ≫
      T.toFunctor.map (((M.centerLeft.obj Z).2.β S).hom.unmop.hom.app m) =
    ((N.centerLeft.obj Z).2.β ((K).obj S)).hom.unmop.hom.app n ≫
      T.toFunctor.map (S.unmop.toFunctor.map (T.inverse.toFunctor.map
        ((conjugateCentralObj T Z).hom.hom.app n))) ≫
      (ModuleFunctor.conjugationTensorIso T.leftEquivalence (ModuleFunctor.centralTranslation Z)
        S.unmop.toModuleFunctor).hom.hom.app n
  erw [centerLeft_crossing, centerLeft_crossing, ModuleFunctor.conjugationTensorIso_app,
    ModuleFunctor.conjugationTensorIso_app]
  exact ModuleFunctor.conjugateTranslation_crossing T.leftEquivalence Z S.unmop.toModuleFunctor n

/-- The corresponding comparison for the reversed right action. -/
theorem centerRightMop_compare :
    MonoidallyIsomorphic N.centerRightMop (M.centerRightMop ⋙ mapEquivalence (K)) := by
  apply compareOver (K) M.centerRightMop N.centerRightMop (conjugateRightCentral T)
  · intro Z W
    rw [centerRightMop_tensor, centerRightMop_tensor]
    exact NatTrans.IsMonoidal.tensor (τ := (conjugateRightCentral T).hom) Z W
  intro Z S
  apply Quiver.Hom.unmop_inj
  apply BimoduleFunctor.Hom.ext
  ext n
  let m := T.inverse.toFunctor.obj n
  change (conjugateRight T Z).hom.hom.app (T.toFunctor.obj (S.unmop.toFunctor.obj m)) ≫
      (ModuleFunctor.conjugationTensorIso T.rightEquivalence S.unmop.asRight
        (ModuleFunctor.centralTranslation Z)).hom.hom.app n ≫
      T.toFunctor.map (((M.centerRightMop.obj Z).2.β S).hom.unmop.hom.app m) =
    ((N.centerRightMop.obj Z).2.β ((K).obj S)).hom.unmop.hom.app n ≫
      T.toFunctor.map (S.unmop.toFunctor.map (T.inverse.toFunctor.map
        ((conjugateRight T Z).hom.hom.app n))) ≫
      (ModuleFunctor.conjugationTensorIso T.rightEquivalence (ModuleFunctor.centralTranslation Z)
        S.unmop.asRight).hom.hom.app n
  erw [centerRightMop_crossing, centerRightMop_crossing, ModuleFunctor.conjugationTensorIso_app,
    ModuleFunctor.conjugationTensorIso_app]
  exact ModuleFunctor.conjugateTranslation_crossing T.rightEquivalence Z S.unmop.asRight n

/-- The right central action is carried to that on the target by the same equivalence. -/
theorem centerRight_compare :
    MonoidallyIsomorphic N.centerRight (M.centerRight ⋙ mapEquivalence (K)) :=
  ((centerRightMop_compare T).whiskerLeft (CenterOpposite.functor D)).trans
    (MonoidallyIsomorphic.assoc _ _ _).symm

open MonoidallyIsomorphic in
/-- Conjugating bimodule endofunctors respects their central functor of two variables. -/
theorem centerPair_compare :
    MonoidallyIsomorphic N.centerPair (M.centerPair ⋙ mapEquivalence (K)) := by
  exact comparePairs (mapEquivalence (K)) (centerLeft_compare T) (centerRight_compare T)

end CatLib.FiniteSemisimpleBimoduleCategory
