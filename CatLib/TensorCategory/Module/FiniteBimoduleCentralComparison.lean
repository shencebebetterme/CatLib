/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-27 16:09:33 +08:00
-/
module

public import CatLib.CategoryTheory.Monoidal.CenterComparison
public import CatLib.TensorCategory.Module.FiniteBimoduleIntertwiner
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
namespace CatLib.FiniteBimoduleCategory
open CategoryTheory MonoidalCategory MonoidalOpposite MonoidalLeftAction Limits
open Functor.LaxLeftLinear Functor.LaxMonoidal FusionCenter
attribute [local instance] monoidalOppositeLeftAction
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1400000
set_option maxRecDepth 4600
set_option synthInstance.maxSize 4096
variable {k : Type*} [Field k] {C D : Type*} [Category* C] [Category* D]
    [FiniteMultitensorCategory k C] [FiniteMultitensorCategory k D] {M N : FiniteBimoduleCategory k C D}

open scoped MonoidalLeftAction MonoidalRightAction

variable (T : BimoduleFunctor C D M.carrier N.carrier) [T.toFunctor.IsEquivalence]
local notation "K" => conjugate T

/-- On underlying endofunctors this comparison is the left lineator. -/
def leftComparison :
    N.centerLeft ⋙ Center.forget N.endCat ≅
      M.centerLeft ⋙ Center.forget M.endCat ⋙ (K) :=
  NatIso.ofComponents (leftComparisonObj T) (by
    intro X Y f
    apply N.endEmbedding.map_injective
    apply Quiver.Hom.unmop_inj
    apply BimoduleFunctor.Hom.ext
    ext n
    exact ModuleFunctor.conjugateTranslation_natural T.leftEquivalence f n)

/-- Conjugation respects the left central action. -/
theorem centerLeft_compare :
    MonoidallyIsomorphic N.centerLeft (M.centerLeft ⋙ mapEquivalence (K)) := by
  apply compareOver (K) M.centerLeft N.centerLeft (leftComparison T)
  · intro Z W
    apply N.endEmbedding.map_injective
    apply Quiver.Hom.unmop_inj
    apply BimoduleFunctor.Hom.ext
    ext n
    let m := T.inverse.toFunctor.obj n
    let b := T.toFunctor.obj (W.1 ⊙ₗ m)
    rw [MonoidalCategory.tensorHom_def']
    change (μ N.centerLeft Z W).f.f.unmop.hom.hom.app n ≫ (conjugateCentralObj T (Z ⊗ W)).hom.hom.app n =
      (Z.1 ⊴ₗ (conjugateCentralObj T W).hom.hom.app n ≫ (conjugateCentralObj T Z).hom.hom.app b) ≫
      (μ (K) (M.centerLeft.obj Z).1 (M.centerLeft.obj W).1).f.unmop.hom.hom.app n ≫
        T.toFunctor.map ((μ M.centerLeft Z W).f.f.unmop.hom.hom.app m)
    erw [centerLeft_tensor, centerLeft_tensor, conjugate_tensor, Category.assoc,
      ModuleFunctor.conjugationTensorIso_app]
    exact ModuleFunctor.conjugateTranslation_tensor T.leftEquivalence Z W n
  intro Z S
  apply N.endEmbedding.map_injective
  apply Quiver.Hom.unmop_inj
  apply BimoduleFunctor.Hom.ext
  ext n
  let m := T.inverse.toFunctor.obj n
  change (conjugateCentralObj T Z).hom.hom.app (T.toFunctor.obj (S.1.unmop.obj.toFunctor.obj m)) ≫
      (μ (K) (M.centerLeft.obj Z).1 S).f.unmop.hom.hom.app n ≫
      T.toFunctor.map (((M.centerLeft.obj Z).2.β S).hom.f.unmop.hom.hom.app m) =
    ((N.centerLeft.obj Z).2.β ((K).obj S)).hom.f.unmop.hom.hom.app n ≫
      T.toFunctor.map (S.1.unmop.obj.toFunctor.map (T.inverse.toFunctor.map
        ((conjugateCentralObj T Z).hom.hom.app n))) ≫
      (μ (K) S (M.centerLeft.obj Z).1).f.unmop.hom.hom.app n
  erw [centerLeft_crossing, centerLeft_crossing, conjugate_tensor, conjugate_tensor,
    ModuleFunctor.conjugationTensorIso_app, ModuleFunctor.conjugationTensorIso_app]
  exact ModuleFunctor.conjugateTranslation_crossing T.leftEquivalence Z S.1.unmop.obj n

/-- On underlying endofunctors this comparison is the right lineator. -/
def rightComparison :
    N.centerRightMop ⋙ Center.forget N.endCat ≅
      M.centerRightMop ⋙ Center.forget M.endCat ⋙ (K) :=
  NatIso.ofComponents (rightComparisonObj T) (by
    intro X Y f
    apply N.endEmbedding.map_injective
    apply Quiver.Hom.unmop_inj
    apply BimoduleFunctor.Hom.ext
    ext n
    exact ModuleFunctor.conjugateTranslation_natural T.rightEquivalence f n)

/-- Conjugation respects the right central action. -/
theorem centerRightMop_compare :
    MonoidallyIsomorphic N.centerRightMop (M.centerRightMop ⋙ mapEquivalence (K)) := by
  apply compareOver (K) M.centerRightMop N.centerRightMop (rightComparison T)
  · intro Z W
    apply N.endEmbedding.map_injective
    apply Quiver.Hom.unmop_inj
    apply BimoduleFunctor.Hom.ext
    ext n
    let m := T.inverse.toFunctor.obj n
    let b := T.toFunctor.obj (W.1 ⊙ₗ m)
    rw [MonoidalCategory.tensorHom_def']
    change (μ N.centerRightMop Z W).f.f.unmop.hom.hom.app n ≫ (conjugateRight T (Z ⊗ W)).hom.hom.app n =
      (Z.1 ⊴ₗ (conjugateRight T W).hom.hom.app n ≫ (conjugateRight T Z).hom.hom.app b) ≫
      (μ (K) (M.centerRightMop.obj Z).1 (M.centerRightMop.obj W).1).f.unmop.hom.hom.app n ≫
        T.toFunctor.map ((μ M.centerRightMop Z W).f.f.unmop.hom.hom.app m)
    erw [centerRightMop_tensor, centerRightMop_tensor, conjugate_tensor_right, Category.assoc,
      ModuleFunctor.conjugationTensorIso_app]
    exact ModuleFunctor.conjugateTranslation_tensor T.rightEquivalence Z W n
  intro Z S
  apply N.endEmbedding.map_injective
  apply Quiver.Hom.unmop_inj
  apply BimoduleFunctor.Hom.ext
  ext n
  let m := T.inverse.toFunctor.obj n
  change (conjugateRight T Z).hom.hom.app (T.toFunctor.obj (S.1.unmop.obj.toFunctor.obj m)) ≫
      (μ (K) (M.centerRightMop.obj Z).1 S).f.unmop.hom.hom.app n ≫
      T.toFunctor.map (((M.centerRightMop.obj Z).2.β S).hom.f.unmop.hom.hom.app m) =
    ((N.centerRightMop.obj Z).2.β ((K).obj S)).hom.f.unmop.hom.hom.app n ≫
      T.toFunctor.map (S.1.unmop.obj.toFunctor.map (T.inverse.toFunctor.map
        ((conjugateRight T Z).hom.hom.app n))) ≫
      (μ (K) S (M.centerRightMop.obj Z).1).f.unmop.hom.hom.app n
  erw [centerRightMop_crossing, centerRightMop_crossing, conjugate_tensor_right, conjugate_tensor_right,
    ModuleFunctor.conjugationTensorIso_app, ModuleFunctor.conjugationTensorIso_app]
  exact ModuleFunctor.conjugateTranslation_crossing T.rightEquivalence Z (M.endEmbedding.obj S).unmop.asRight n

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

end CatLib.FiniteBimoduleCategory
