/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-15 13:53:59 +08:00
-/
module

public import CatLib.FusionCategory.MoritaWitness
public import CatLib.TensorCategory.Module.DoubleDualAction
public import CatLib.TensorCategory.Module.ExactPair
public import CatLib.TensorCategory.Module.MoritaTransport
public import CatLib.TensorCategory.Module.RegularDual

/-! # Tensor functor from a regular restriction of the dual action

Suppose the action of a tensor category E on M via the dual of C is
equivalent to the regular action of E. Restricting the canonical double
dual action to E and applying this equivalence gives a linear tensor
functor from C to E with the product reversed.
-/

@[expose] public section
noncomputable section
namespace CatLib.DualModuleCategory
open CategoryTheory MonoidalCategory MonoidalLeftAction MonoidalOpposite Limits
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 1200000

variable (k : Type*) [Field k] {C E M : Type*} [Category* C] [FusionCategory k C]
    [Category* E] [FusionCategory k E]
    [Category* M] [Abelian M] [Linear k M] [MonoidalLeftAction C M] [LinearModuleCategory C M k]
    (J : E ⥤ DualModuleCategory C M k) [J.Monoidal] [J.Linear k]

/-- The restriction of the double dual action along a functor with
regular action takes values in the reverse tensor category of its source. -/
theorem of_regular_restriction :
    letI := RestrictAction.action J M
    ModuleEquivalence E M E →
      ∃ F : C ⥤ Eᴹᵒᵖ, Nonempty F.Monoidal ∧ F.Additive ∧ F.Linear k := by
  let := RestrictAction.action J M
  intro T
  let (m : M) : (actionRight C m).Additive := Functor.additive_of_preserves_binary_products _
  let (m : M) : (actionRight E m).Linear k := {
    map_smul := fun {_ _} f r =>
      congrArg (fun a => a.unmop.hom.hom.app m) (J.map_smul r f) }
  let (Y : E) : (actionRight E Y).Linear k := inferInstanceAs ((tensorRight Y).Linear k)
  let (Y : E) : (actionLeft E Y).Additive := inferInstanceAs (tensorLeft Y).Additive
  let (Y : E) : (actionLeft E Y).Linear k := inferInstanceAs ((tensorLeft Y).Linear k)
  let : T.inverse.toFunctor.Linear k := ModuleFunctor.linearOfAction k T.inverse.toModuleFunctor
  let B := MoritaDualEquivalence.transport T.inverse (regularMoritaDualEquivalence k E)
  let := B.equiv.inverseMonoidal
  let : B.equiv.inverse.Linear k := inferInstance
  let : B.equiv.inverse.Additive := inferInstance
  let F := doubleDualAction k C M ⋙ dualTensorFunctor k J M ⋙ B.equiv.inverse
  exact ⟨F, ⟨inferInstance⟩, inferInstance, inferInstance⟩

end CatLib.DualModuleCategory
