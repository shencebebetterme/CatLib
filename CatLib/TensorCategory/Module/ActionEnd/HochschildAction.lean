/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-21 15:38:21 +08:00
-/
module

public import CatLib.TensorCategory.Module.ActionEnd.ModularOperators

/-! # The projective modular action on graded Hochschild cohomology -/

@[expose] public section
noncomputable section
namespace CatLib.AdjointEnd
open CategoryTheory MonoidalCategory Category ActionEnd TensorFunctor MonObj
attribute [local instance] regularLinearModuleCategory Abelian.hasFiniteBiproducts
open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 850000
universe v
variable (k : Type v) [Field k] (C : Type*) [Category.{v} C] [FiniteTensorCategory k C]
local notation "A" => obj k C
local notation "U" => right k C C
local notation "I" => identity k C C
local notation "π" => projection k C
local notation "B" => Mon.X (inducedUnitAlgebra (adj k C C))

open Abelian GradedModular Matrix Matrix.SpecialLinearGroup ModularGroup
open scoped DirectSum MatrixGroups
attribute [local instance] ProjectiveEvaluation.abelian

variable [BraidedCategory C] (r : RibbonStructure C) (l : obj k C ⟶ 𝟙_ C)
local notation "s" => fourier k C l
local notation "t" => Iso.hom (twistOperator k C r)

/-- Precisely the two Lyubashenko relations (7.6), evaluated at the explicit
operators on the regular action end. No invertibility premise is needed. -/
structure ModularRelations : Prop where
  cube : ∃ c : kˣ, t ≫ s ≫ t ≫ s ≫ t ≫ s = (c : k) • (s ≫ s)
  fourth : s ≫ s ≫ s ≫ s = r.θ.inv.app A

variable {k C r l} (h : ModularRelations k C r l)

include h in
theorem invertible : IsIso s := by
  have i : IsIso (s ≫ s ≫ s ≫ s) := by rw [h.fourth]; infer_instance
  have : Mono s := mono_of_mono s (s ≫ s ≫ s)
  have : IsIso ((s ≫ s ≫ s) ≫ s) := by simp only [assoc]; exact i
  have : Epi s := epi_of_epi (s ≫ s ≫ s) s
  exact isIso_of_mono_of_epi s

def fourierIso (h : ModularRelations k C r l) : A ≅ A :=
  letI := invertible h
  asIso s

theorem relations : Relations k r (fourierIso h) (twistOperator k C r) :=
  ⟨h.cube,h.fourth⟩

universe w z
variable [IsAlgClosed k] [HasExt.{w} C] [HasExt.{z} (RightExactLinearFunctor k C C)]

variable (k C) in
abbrev HH (n : ℕ) := Ext.{z} (identity k C C) (identity k C C) n

variable (k C) in
def comparison (n : ℕ) : HH k C n ≃ₗ[k] Ext.{w} (𝟙_ C) A n :=
  hochschildCohomology k C C (regularExactModuleAction C) n

/-- Theorem 7.6 from the cited modular relations. The same multiplier
acts in every degree of the actual direct sum. -/
theorem hochschildAction (h : ModularRelations k C r l) :
    ∃! ρ : SL(2,ℤ) →* PGL k (⨁ n, HH k C n),
      ρ S = project k _ (total (onDegree (comparison k C) (fourierIso h))) ∧
      ρ T = project k _ (total (onDegree (comparison k C) (twistOperator k C r))) :=
  from_relations _ _ r (relations h) (comparison k C)

end CatLib.AdjointEnd
