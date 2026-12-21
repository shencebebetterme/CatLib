/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-21 16:21:08 +08:00
-/
module

public import CatLib.TensorCategory.Module.ActionEnd.FourthPower

/-! # Projective modular action from nondegeneracy alone -/

@[expose] public section
noncomputable section
namespace CatLib.AdjointEnd
open CategoryTheory MonoidalCategory Category ActionEnd TensorFunctor MonObj
attribute [local instance] regularLinearModuleCategory Abelian.hasFiniteBiproducts
open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 850000
universe v
variable (k : Type v) [Field k] (C : Type (v+1)) [Category.{v} C] [FiniteTensorCategory k C]
local notation "A" => obj k C
local notation "U" => right k C C
local notation "I" => identity k C C
local notation "π" => projection k C
local notation "B" => Mon.X (inducedUnitAlgebra (adj k C C))

open BraidedCategory MonoidalOpposite DualModuleCategory
local notation "Z" => Mon.X (inducedUnitAlgebra (liftAdj k C C))
set_option maxRecDepth 4500

variable [BraidedCategory C]
local notation "a" => act k C
local notation "b" => slide k C
local notation "p" => insert k C

variable (r : RibbonStructure C)
variable {k C}
open Abelian GradedModular Matrix Matrix.SpecialLinearGroup ModularGroup
open scoped DirectSum MatrixGroups
attribute [local instance] ProjectiveEvaluation.abelian
universe w z
variable [IsAlgClosed k] [HasExt.{w} C] [HasExt.{z} (RightExactLinearFunctor k C C)]

/-- Theorem 7.6. The form, relations and action are all constructed. -/
theorem modular_action (nd : Nondegenerate k C) :
    ∃ f : A ⟶ 𝟙_ C, Invariant k C f ∧ normalized k C f ∧
      ∃ h : ModularRelations k C r f,
        ∃! ρ : SL(2,ℤ) →* PGL k (⨁ n, HH k C n),
          ρ S = project k _ (total (onDegree (comparison k C) (fourierIso h))) ∧
          ρ T = project k _ (total (onDegree (comparison k C) (twistOperator k C r))) := by
  obtain ⟨f,h,n,d⟩ := modular_relations r nd
  exact ⟨f,h,n,d,hochschildAction d⟩

end CatLib.AdjointEnd
