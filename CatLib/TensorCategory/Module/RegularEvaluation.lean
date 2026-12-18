/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-18 12:35:13 +08:00
-/
module

public import CatLib.TensorCategory.Module.Conjugation
public import CatLib.TensorCategory.Module.RegularMonoidal
public import CatLib.TensorCategory.Module.RegularModuleFunctors
public import CatLib.TensorCategory.Module.ExactModuleConverse

/-! # Commuting endofunctors of a regular action -/

@[expose] public section
noncomputable section
namespace CatLib.ModuleFunctor
open CategoryTheory MonoidalCategory MonoidalLeftAction
open scoped MonoidalLeftAction
set_option backward.isDefEq.respectTransparency false
variable {B N : Type*} [Category* B] [MonoidalCategory B] [Category* N] [MonoidalLeftAction B N]
    (w : N) [(actionRight B w).IsEquivalence]

def orbitEquivalence (B : Type*) [Category* B] [MonoidalCategory B] [MonoidalLeftAction B N]
    (w : N) [(actionRight B w).IsEquivalence] : ModuleEquivalence B B N where
  toModuleFunctor := actionRightModuleFunctor w
  isEquivalence := inferInstanceAs (actionRight B w).IsEquivalence

/-- An equivariant endofunctor of a regular orbit is a right translation.
The tensor product here is composition in diagrammatic order. -/
def regularEvaluation : ModuleFunctor B N N ≌ B :=
  let T := orbitEquivalence B w
  (congr T T).symm.trans (regularEquivalence B B)

instance regularEvaluation_monoidal : (regularEvaluation (B := B) w).functor.Monoidal := by
  let : (regularEvaluation (B := B) w).inverse.Monoidal :=
    (inferInstance : (regularAction B B ⋙
      (congr (orbitEquivalence B w) (orbitEquivalence B w)).functor).Monoidal)
  exact (regularEvaluation (B := B) w).symm.inverseMonoidal

/-- Evaluation at the base point computes the underlying object. -/
def regularEvaluationIso :
    (regularEvaluation (B := B) w).functor ⋙ actionRight B w ≅
      forget ⋙ (evaluation N N).obj w := by
  let a := (actionRight B w).asEquivalence
  let u (F : ModuleFunctor B N N) :=
    a.counitIso.app (F.toFunctor.obj ((𝟙_ B) ⊙ₗ w)) ≪≫ F.toFunctor.mapIso (λₗ[B] w)
  refine NatIso.ofComponents u ?_
  intro F G f
  change (a.inverse ⋙ a.functor).map (f.hom.app ((𝟙_ B) ⊙ₗ w)) ≫
    a.counitIso.hom.app _ ≫ G.toFunctor.map (λₗ[B] w).hom =
      (a.counitIso.hom.app _ ≫ F.toFunctor.map (λₗ[B] w).hom) ≫ f.hom.app w
  rw [← Category.assoc,a.counitIso.hom.naturality,Category.assoc,Category.assoc,
    f.hom.naturality]
  rfl

end CatLib.ModuleFunctor
