/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-21 11:06:50 +08:00
-/
module

public import CatLib.TensorCategory.Center.BrauerPicard
public import CatLib.TensorCategory.Module.MoritaCompositionWitness
public import CatLib.TensorCategory.Module.Resize
public import CatLib.TensorCategory.Module.BimoduleTensorSource

/-! # Mixed module functors between two Morita representatives

For C–D and C–E bimodules M and P, precomposition and postcomposition
make the category of C-module functors from M to P a D–E bimodule.
The Morita equivalence on Hom categories identifies its dual with E.
-/

@[expose] public section
noncomputable section
namespace CatLib.MoritaModule
open CategoryTheory Limits MonoidalCategory MonoidalLeftAction MonoidalOpposite
open DualModuleCategory RightExactModuleFunctor
open scoped MonoidalLeftAction MonoidalRightAction CategoryTheory.Prod
set_option maxHeartbeats 2000000
set_option maxRecDepth 5000
set_option synthInstance.maxSize 4096
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.instanceSearchTypes false

universe u v w
variable {k : Type*} [Field k] {C D E : Type u}
    [Category.{v} C] [Category.{v} D] [Category.{v} E]
    [FiniteTensorCategory k C] [FiniteTensorCategory k D] [FiniteTensorCategory k E]
    (M : MoritaModule k C D) (P : MoritaModule k C E)
local notation "R" => RightExactModuleFunctor C M.carrier P.carrier k
local notation "A" => (DualModuleCategory C M.carrier k)ᴹᵒᵖ
local notation "J" => M.dual.reverseEquivalence.functor
attribute [local instance] RightExactModuleFunctor.abelian

@[instance_reducible] def preAction : MonoidalLeftAction D (R) :=
  RestrictAction.action (J) (R)

attribute [local instance] preAction

theorem preLinear : LinearModuleCategory D (R) k := by
  let d := reverseFiniteMultitensorOfExact k M.exactAction
  let : RigidCategory (A) := d.rigid
  let := precompositionLinearModuleCategory k M.exactAction P.exactAction
  let : (J).Additive := Functor.additive_of_preserves_binary_products _
  exact RestrictAction.linear (M := R) (J) k

theorem preExact : IsExactModuleAction D (R) := by
  let d := reverseFiniteMultitensorOfExact k M.exactAction
  exact RestrictAction.exact (J) (precompositionExact k M.exactAction P.exactAction)

attribute [local instance] preLinear

/-- The right E-action is given by postcomposition with the translations of P. -/
def mixedDual : MoritaDualEquivalence (C := D) (D := E) k (R) := by
  let d := reverseFiniteMultitensorOfExact k M.exactAction
  let : RigidCategory (A) := d.rigid
  let := precompositionLinearModuleCategory k M.exactAction P.exactAction
  let H := moritaHomEquivalence k M.carrier M.exactAction P.exactAction P.exactAction M.dual.faithful
  let : H.functor.Monoidal := moritaHom_monoidal k M.carrier P.exactAction
  let : H.functor.Linear k := moritaHom_linear k M.carrier P.exactAction P.exactAction
  let F := P.dual.endEquivalence.trans H
  let : F.functor.Monoidal := inferInstanceAs
    (P.dual.endEquivalence.functor ⋙ H.functor).Monoidal
  let : F.functor.Linear k := inferInstanceAs
    ((P.dual.endEquivalence.functor ⋙ H.functor).Linear k)
  exact (MoritaDualEquivalence.ofEndEquivalence k F).restrictAlong (J)

@[instance_reducible] def postAction : MonoidalRightAction E (R) :=
  (M.mixedDual P).rightAction
attribute [local instance] postAction

@[instance_reducible] def mixedAction : BimoduleCategory D E (R) :=
  (M.mixedDual P).bimoduleCategory
attribute [local instance] mixedAction

theorem mixed_realization :
    ∃ N : MoritaModule k D E, Nonempty (BimoduleCategoryEquivalence D E N.carrier (R)) := by
  let := RightExactModuleFunctor.finiteAbelian k C M.carrier P.carrier
  let := RightExactModuleFunctor.locallySmall_of_separator (C := C) (M := M.carrier) (P := P.carrier) (k := k)
  obtain ⟨U,c,a,l,act,lin,fin,ex,T,hT⟩ := LinearAction.resize.{v} (k := k) (M.preExact P)
  let J' := T.inverse
  let : J'.toFunctor.Linear k := ModuleFunctor.linearOfAction k J'.toModuleFunctor
  let N : MoritaModule k D E := { carrier := U, exactAction := ex, dual := (M.mixedDual P).transport J' }
  let : MonoidalRightAction E U := N.right
  let : BimoduleCategory D E U := N.bimodule
  exact ⟨N,⟨((M.mixedDual P).transportComparison J').equivalence.symm⟩⟩

end CatLib.MoritaModule
