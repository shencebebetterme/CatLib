/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-19 21:46:20 +08:00
-/
module

public import CatLib.TensorCategory.RelativeSequence.RightComparison
public import CatLib.TensorCategory.RelativeSequence.TranslationFamily

/-! # Reconstruction of the quotient from jointly natural translations -/

@[expose] public section
noncomputable section
namespace CatLib.RelativeSequence.ExteriorRight
open CategoryTheory Limits MonoidalCategory MonoidalLeftAction
open scoped MonoidalLeftAction Classical
open Functor.OplaxLeftLinear Functor.LaxLeftLinear Functor.LeftLinear
set_option maxRecDepth 4600
set_option maxHeartbeats 1100000
set_option synthInstance.maxSize 4096
universe l u v w
open MonoidalOpposite
open scoped CategoryTheory.Prod MonoidalRightAction
attribute [local instance] Abelian.hasFiniteBiproducts endofunctorMonoidalCategory
set_option backward.isDefEq.respectTransparency false
open DualModuleCategory
variable {k : Type v} [Field k] {Q E L : Type*} {W : Type (v+1)}
    [Category.{v} Q] [Category.{v} E] [Category.{v} L] [Category.{v} W]
    [FiniteTensorCategory k Q] [FiniteTensorCategory k E]
    [Abelian L] [Linear k L] [Abelian W] [Linear k W]
    [MonoidalLeftAction E W] [LinearModuleCategory E W k]
    (T : DeligneTensorProduct.{v,v+1} k Q L W)
    (P : Q ⥤ ModuleFunctor E W W) [P.Monoidal]
    (p : translationFamily P (slice T) ≅ T.tensor.obj)

variable (k) in
/-- A rigid family of equivariant translations takes values in the
right exact linear endofunctors. -/
def liftTranslations : Q ⥤ RightExactModuleFunctor E W W k := by
  letI := actionOfMonoidalFunctorToEndofunctorMop (reversedFunctor (P ⋙ ModuleFunctor.forget))
  exact (rightExactModuleFunctor E W W k).lift P fun X =>
    ⟨(actionLeft_exact (M := W) (mop X)).2,ModuleFunctor.linearOfAction k (P.obj X)⟩

instance liftTranslations_monoidal : (liftTranslations k P).Monoidal := monoidalLift _ _ _

local notation "G" => reversedFunctor (liftTranslations k P)
local notation "A" => RestrictAction.action (G) W

/-- The identity on the Deligne product intertwines the translations
with the canonical right multiplication action. -/
def translationComparison :
    letI := rightAction T
    IdentityLineator.Comparison (rightAction T) := by
  letI := A
  let e : FreeModulePresentation.pair Qᴹᵒᵖ (slice T) ≅
      ((unmopFunctor Q).prod (𝟭 L)) ⋙ T.tensor.obj :=
    Functor.isoWhiskerLeft ((unmopFunctor Q).prod (𝟭 L)) p
  exact ⟨A,rightComparisonOfAction T (A) (slice T) e fun X =>
    ((liftTranslations k P).obj X.unmop).property⟩

/-- Corestrict the double-dual action to the translated quotient factor. -/
def fromTranslations :
    letI := rightAction T
    E ⥤ DualModuleCategory Qᴹᵒᵖ W k := by
  letI := rightAction T
  exact doubleDualAction k E W ⋙ dualTensorFunctor k (G) W ⋙
    reversedFunctor (IdentityLineator.mapExact (translationComparison T P p) k)

local notation "F" => fromTranslations T P p

instance fromTranslations_monoidal :
    letI := rightAction T
    (F).Monoidal := by
  let := rightAction T
  unfold fromTranslations
  infer_instance

instance fromTranslations_linear :
    letI := rightAction T
    letI := additive T
    letI := linear T
    (F).Linear k := by
  let := rightAction T
  let := additive T
  let := linear T
  constructor
  intro X Y g r
  apply Quiver.Hom.unmop_inj
  apply ObjectProperty.hom_ext
  apply ModuleFunctor.Hom.ext
  ext w
  exact (actionRight E w).map_smul r g

end CatLib.RelativeSequence.ExteriorRight
