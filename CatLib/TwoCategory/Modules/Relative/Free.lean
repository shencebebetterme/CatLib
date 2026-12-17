/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-14 23:08:02 +08:00
-/
module

public import CatLib.TwoCategory.Modules.Relative.Actions
public import CatLib.TwoCategory.Modules.Relative.Basic
public import CatLib.FusionCategory.Deligne.Factors

/-! # The free bimodule

Two commuting tensor functors into a fusion category act by tensoring on
the right. Applied to the two factor inclusions this realizes the free
bimodule as the Deligne product of the reversed and ordinary categories.
-/

@[expose] public section
noncomputable section
namespace CatLib.FiniteSemisimpleBimoduleCategory
open CategoryTheory MonoidalCategory MonoidalOpposite DeligneTensorProduct Limits
open scoped MonoidalLeftAction MonoidalRightAction
attribute [local instance] endofunctorMonoidalCategory
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1400000
set_option quotPrecheck false
universe u

section Commuting
variable (k : Type*) [Field k] {C D E : Type*} [Category* C] [Category* D] [Category* E]
    [FusionCategory k C] [FusionCategory k D] [FusionCategory k E]
    {L : Cᴹᵒᵖ ⥤ E} {R : D ⥤ E} [L.Monoidal] [R.Monoidal]
    [L.Additive] [R.Additive] [L.Linear k] [R.Linear k]

/-- The bimodule defined by `X · m = m ⊗ L(X)` and `m · Y = m ⊗ R(Y)`. -/
def ofCommutingTranslations (t : CommutingTranslations L R) :
    FiniteSemisimpleBimoduleCategory k C D := by
  let J := MonoidalRightAction.curriedAction E E
  letI := CommutingTranslations.leftAction (L ⋙ J)
  letI := CommutingTranslations.rightAction (R ⋙ J)
  letI := (t.map J).bimodule
  let (X : C) : Projective X := projective_of_semisimple (IsMultifusionCategory.semisimple (k := k)) X
  let (Y : D) : Projective Y := projective_of_semisimple (IsMultifusionCategory.semisimple (k := k)) Y
  exact {
    carrier := E
    semisimple := IsMultifusionCategory.semisimple (k := k)
    leftAt m := by
      let F := (mopFunctor C ⋙ L) ⋙ tensorLeft m
      exact ⟨(exact_of_all_projective F).2, inferInstanceAs (F.Linear k)⟩
    leftBy X := (regular k E).rightBy (L.obj (mop X))
    rightAt m := by
      let F := R ⋙ tensorLeft m
      exact ⟨(exact_of_all_projective F).2, inferInstanceAs (F.Linear k)⟩
    rightBy Y := (regular k E).rightBy (R.obj Y) }

end Commuting

variable (k : Type u) [Field k] [IsAlgClosed k] (C : Type (u+1)) [Category.{u} C] [FusionCategory k C]
attribute [local instance] FusionCategory.reverseTensor fusionProductCategory
local notation "E" => FusionProduct k Cᴹᵒᵖ C
local notation "T" => purePairs k Cᴹᵒᵖ C

/-- Factor inclusion of the reversed tensor category. -/
abbrev freeLeftFactor : Cᴹᵒᵖ ⥤ E :=
  (𝟭 Cᴹᵒᵖ ⋙ Prod.sectL Cᴹᵒᵖ (𝟙_ C)) ⋙ (T)

/-- Factor inclusion of the ordinary tensor category. -/
abbrev freeRightFactor : C ⥤ E :=
  (𝟭 C ⋙ Prod.sectR (𝟙_ Cᴹᵒᵖ) C) ⋙ (T)

/-- The images of the two tensor factors commute. -/
def freeTranslations : CommutingTranslations (freeLeftFactor k C) (freeRightFactor k C) :=
  (CommutingTranslations.pair (𝟭 Cᴹᵒᵖ) (𝟭 C)).map (T)

/-- The free bimodule on a single generator, realized on `Cᴹᵒᵖ ⊠ C`. -/
def free : FiniteSemisimpleBimoduleCategory.{u+1,u} k C C := by
  letI : (freeLeftFactor k C).Additive := inferInstanceAs (leftFactor k Cᴹᵒᵖ C).Additive
  letI : (freeRightFactor k C).Additive := inferInstanceAs (rightFactor k Cᴹᵒᵖ C).Additive
  letI : (freeLeftFactor k C).Linear k := inferInstanceAs ((leftFactor k Cᴹᵒᵖ C).Linear k)
  letI : (freeRightFactor k C).Linear k := inferInstanceAs ((rightFactor k Cᴹᵒᵖ C).Linear k)
  exact ofCommutingTranslations k (freeTranslations k C)

theorem free_left (X : C) (m : (free k C).carrier) :
    X ⊙ₗ m = (show E from m) ⊗ (leftFactor k Cᴹᵒᵖ C).obj (mop X) := rfl

theorem free_right (m : (free k C).carrier) (Y : C) :
    m ⊙ᵣ Y = (show E from m) ⊗ (rightFactor k Cᴹᵒᵖ C).obj Y := rfl

end CatLib.FiniteSemisimpleBimoduleCategory
