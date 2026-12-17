/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-18 05:39:35 +08:00
-/
module

public import CatLib.TensorCategory.Module.BimoduleCategory
public import CatLib.TensorCategory.Module.Conjugation
public import CatLib.TensorCategory.Module.RegularMonoidal

/-! # The right action on a regular left module -/

@[expose] public section
noncomputable section
namespace CatLib.ModuleEquivalence
open CategoryTheory MonoidalCategory MonoidalRightAction
open scoped MonoidalRightAction
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000
variable {C M : Type*} [Category* C] [MonoidalCategory C] [Category* M]
    [MonoidalLeftAction C M] [MonoidalRightAction C M] [b : BimoduleCategory C C M]
    (T : ModuleEquivalence C C M)

/-- Conjugate right translation by the equivalence and evaluate at the unit. -/
def regularTwist : C ⥤ C :=
  b.rightTranslations ⋙ (ModuleFunctor.congr T T).inverse ⋙
    (ModuleFunctor.regularEquivalence C C).functor

instance : T.regularTwist.Monoidal := by
  let E := ModuleFunctor.congr T T
  let F := (ModuleFunctor.regularEquivalence C C).symm
  let : F.functor.Monoidal := (inferInstance : (ModuleFunctor.regularAction C C).Monoidal)
  let := F.inverseMonoidal
  let := E.inverseMonoidal
  exact (inferInstance : (b.rightTranslations ⋙ E.inverse ⋙ F.inverse).Monoidal)

theorem regularTwist_eq :
    T.regularTwist = actionLeft C (T.toFunctor.obj (𝟙_ C)) ⋙ T.toFunctor.asEquivalence.inverse := rfl

/-- The intertwiner moving an object past the chosen generator. -/
def regularTwistIso : T.regularTwist ⋙ T.toFunctor ≅ actionLeft C (T.toFunctor.obj (𝟙_ C)) :=
  Functor.isoWhiskerLeft (actionLeft C (T.toFunctor.obj (𝟙_ C))) T.toFunctor.asEquivalence.counitIso ≪≫
    Functor.rightUnitor _

theorem regularTwist_isEquivalence [(actionLeft C (T.toFunctor.obj (𝟙_ C))).IsEquivalence] :
    T.regularTwist.IsEquivalence := by
  rw [regularTwist_eq]
  infer_instance

end CatLib.ModuleEquivalence
