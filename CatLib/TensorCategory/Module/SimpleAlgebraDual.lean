/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-12 14:46:35 +08:00
-/
module

public import CatLib.TensorCategory.Module.SimpleAlgebraExact
public import CatLib.TensorCategory.Module.ExactDual
public import CatLib.TensorCategory.Module.ActionFirstRightExact

/-! # The tensor category dual to modules over a simple algebra

The regular bimodule is the value of the unit of the dual under the
Eilenberg–Watts equivalence. Hence its simplicity supplies the simple
unit condition in addition to exactness. No separability assumption
is made on the algebra.
-/

@[expose] public section
noncomputable section
namespace CatLib.Bimodule

open CategoryTheory MonoidalCategory MonoidalLeftAction MonoidalOpposite Limits
open scoped MonoidalLeftAction
set_option backward.isDefEq.respectTransparency false

variable (k : Type*) [Field k] {C : Type*} [Category* C] [FiniteTensorCategory k C]
    (A : Mon C)

local notation "M" => RightModules A.X
local notation "D" => DualModuleCategory C M k

/-- Right modules over any algebra object form a linear module category.
The action on the acting argument is exact by rigidity. -/
theorem linearModuleCategory : LinearModuleCategory C M k := by
  let := RightModules.finiteAbelian_of_preservesFiniteColimits k A.X
  exact {
    additive_left _ := inferInstance
    linear_left _ := inferInstance
    linear_right _ := inferInstance
    rightExact_right _ := inferInstance
    leftExact_right m := actionRight_preservesFiniteLimits k m }

/-- The unit of the dual acts by the identity. Evaluating on the regular
module thus recovers the regular bimodule. -/
def evaluateUnitIso :
    (RightExactModuleFunctor.evaluate k A A).functor.obj (𝟙_ D).unmop ≅
      (toActionModules A A).obj (Bimod.regular A) := by
  refine Monad.Algebra.isoMk (Iso.refl _) ?_
  change A.X ⊴ₗ 𝟙 (right (Bimod.regular A)) ≫ _ =
    (𝟙 _ ≫ _) ≫ 𝟙 _
  simp
  rfl

variable [Simple ((toActionModules A A).obj (Bimod.regular A))]

/-- For a simple algebra the dual has simple tensor unit. -/
theorem simple_dual_unit : Simple (𝟙_ D) := by
  let e := (unmopEquiv (RightExactModuleFunctor C M M k)).trans
    (RightExactModuleFunctor.evaluate k A A)
  have : Simple (e.functor.obj (𝟙_ D)) := Simple.of_iso (evaluateUnitIso k A)
  exact e.functor.simple_of_simple_obj _

/-- The dual to modules over a simple algebra is a finite tensor category.
This is the Morita target in the corrected proof of EGNO 8.12.3. -/
@[instance_reducible] def finiteTensorOfSimple [IsAlgClosed k] : FiniteTensorCategory k D := by
  let := RightModules.finiteAbelian_of_preservesFiniteColimits k A.X
  let := linearModuleCategory k A
  let d := DualModuleCategory.finiteMultitensorOfExact k (exact_of_simple k A)
  letI := d.toMultitensorCategory.toIsMultitensorCategory
  have := simple_dual_unit k A
  exact { toFiniteMultitensorCategory := d
          toIsTensorCategory := { unit_scalars := split_of_isAlgClosed D k (𝟙_ D) } }

end CatLib.Bimodule
