/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-27 14:11:49 +08:00
-/
module

public import CatLib.TensorCategory.Module.BimoduleFunctorLinear
public import CatLib.TensorCategory.Module.BimoduleInverse
public import CatLib.TensorCategory.Module.Conjugation

/-! # Conjugating bimodule endofunctors

Both module structures on an equivalence use the same underlying
quasi-inverse. Consequently the two one-sided conjugation equivalences
give the same unit and tensorator on underlying functors. This lifts the
monoidal equivalence to bimodule endofunctors.

See Kong–Zheng, *The center functor is fully faithful*, §3, and
quantum-topology R963–R965 (4934c65).
-/

@[expose] public section
noncomputable section
namespace CatLib.BimoduleFunctor
open CategoryTheory MonoidalCategory MonoidalOpposite
attribute [local instance] MonoidalLeftAction.monoidalOppositeLeftAction
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000
set_option synthInstance.maxSize 2048

variable {C D M N : Type*} [Category* C] [Category* D] [Category* M] [Category* N]
    [MonoidalCategory C] [MonoidalCategory D]
    [MonoidalLeftAction C M] [MonoidalRightAction D M] [BimoduleCategory C D M]
    [MonoidalLeftAction C N] [MonoidalRightAction D N] [BimoduleCategory C D N]
    (T : BimoduleFunctor C D M N) [T.toFunctor.IsEquivalence]

local notation "L" => ModuleFunctor.congr T.leftEquivalence T.leftEquivalence
local notation "R" => ModuleFunctor.congr T.rightEquivalence T.rightEquivalence
local notation "A" => BimoduleFunctor C D M M
local notation "B" => BimoduleFunctor C D N N

/-- The equivalence acts on endofunctors by `X ↦ T ∘ X ∘ T⁻¹`. -/
def conjugation : A ≌ B :=
  CategoryTheory.Equivalence.mk
    (precompose T.inverse ⋙ postcompose T)
    (postcompose T.inverse ⋙ precompose T)
    (NatIso.ofComponents (fun X => isoMk
      (ModuleFunctor.forget.mapIso ((L).unitIso.app X.toModuleFunctor))
      ((L).unitIso.hom.app X.toModuleFunctor).comm
      ((R).unitIso.hom.app X.asRight).comm) (by
        intro X Y f
        exact Hom.ext (congrArg ModuleFunctor.Hom.hom ((L).unitIso.hom.naturality f.asLeft))))
    (NatIso.ofComponents (fun X => isoMk
      (ModuleFunctor.forget.mapIso ((L).counitIso.app X.toModuleFunctor))
      ((L).counitIso.hom.app X.toModuleFunctor).comm
      ((R).counitIso.hom.app X.asRight).comm) (by
        intro X Y f
        exact Hom.ext (congrArg ModuleFunctor.Hom.hom ((L).counitIso.hom.naturality f.asLeft))))

/-- The tensor comparison cancels the middle pair of inverse equivalences. -/
instance conjugationMonoidal : T.conjugation.functor.Monoidal := by
  let F := (L).functor
  let G := (R).functor
  let : F.Monoidal := ModuleFunctor.conjugationMonoidal T.leftEquivalence
  let : G.Monoidal := ModuleFunctor.conjugationMonoidal T.rightEquivalence
  refine Functor.CoreMonoidal.toMonoidal {
    εIso := isoMk (ModuleFunctor.forget.mapIso (Functor.Monoidal.εIso F))
      (Functor.Monoidal.εIso F).hom.comm (Functor.Monoidal.εIso G).hom.comm
    μIso := fun X Y => isoMk
      (ModuleFunctor.forget.mapIso (Functor.Monoidal.μIso F X.toModuleFunctor Y.toModuleFunctor))
      (Functor.Monoidal.μIso F X.toModuleFunctor Y.toModuleFunctor).hom.comm
      (Functor.Monoidal.μIso G X.asRight Y.asRight).hom.comm
    μIso_hom_natural_left := fun f Y => Hom.ext (congrArg ModuleFunctor.Hom.hom
      (Functor.LaxMonoidal.μ_natural_left F f.asLeft Y.toModuleFunctor))
    μIso_hom_natural_right := fun X f => Hom.ext (congrArg ModuleFunctor.Hom.hom
      (Functor.LaxMonoidal.μ_natural_right F X.toModuleFunctor f.asLeft))
    associativity := fun X Y Z => Hom.ext (congrArg ModuleFunctor.Hom.hom
      (Functor.LaxMonoidal.associativity F X.toModuleFunctor Y.toModuleFunctor Z.toModuleFunctor))
    left_unitality := fun X => Hom.ext (congrArg ModuleFunctor.Hom.hom
      (Functor.LaxMonoidal.left_unitality F X.toModuleFunctor))
    right_unitality := fun X => Hom.ext (congrArg ModuleFunctor.Hom.hom
      (Functor.LaxMonoidal.right_unitality F X.toModuleFunctor)) }

/-- Turn an intertwining isomorphism into a comparison with conjugation. -/
def conjugationIso
    {X : BimoduleFunctor C D M M} {Y : BimoduleFunctor C D N N}
    (i : T.comp Y ≅ X.comp T) : Y ≅ T.conjugation.functor.obj X :=
  ((BimoduleFunctor.associator T.inverse T Y).symm ≪≫
      (BimoduleFunctor.postcompose Y).mapIso T.asEquivalence.counitIso ≪≫
      BimoduleFunctor.leftUnitor _).symm ≪≫
    (BimoduleFunctor.precompose T.inverse).mapIso i ≪≫
    (BimoduleFunctor.associator T.inverse X T).symm

variable [Preadditive M] [Preadditive N]
    [∀ X : C, (MonoidalLeftAction.actionLeft M X).Additive]
    [∀ X : C, (MonoidalLeftAction.actionLeft N X).Additive]
    [∀ Y : D, (MonoidalRightAction.actionRight M Y).Additive]
    [∀ Y : D, (MonoidalRightAction.actionRight N Y).Additive]

instance conjugationAdditive [T.toFunctor.Additive] : T.conjugation.functor.Additive where
  map_add {X Y f g} := by
    apply Hom.ext
    ext n
    exact T.toFunctor.map_add (f := f.hom.app (T.inverse.toFunctor.obj n))
      (g := g.hom.app (T.inverse.toFunctor.obj n))

variable (k : Type*) [Field k] [Linear k M] [Linear k N]
    [∀ X : C, (MonoidalLeftAction.actionLeft M X).Linear k]
    [∀ X : C, (MonoidalLeftAction.actionLeft N X).Linear k]
    [∀ Y : D, (MonoidalRightAction.actionRight M Y).Linear k]
    [∀ Y : D, (MonoidalRightAction.actionRight N Y).Linear k]

instance conjugationLinear [T.toFunctor.Linear k] : T.conjugation.functor.Linear k where
  map_smul {X Y} f c := by
    apply Hom.ext
    ext n
    exact T.toFunctor.map_smul c (f.hom.app (T.inverse.toFunctor.obj n))

end CatLib.BimoduleFunctor
