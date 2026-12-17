/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-12 14:35:09 +08:00
-/
module

public import CatLib.TensorCategory.Module.PairAction

/-! # Theorem 7.16.1 for the canonical action

Both the linear module structure on the dual and the one on the Deligne
product are constructed from the given exact action. The equivalence is
linear and strong monoidal.
-/

@[expose] public section
noncomputable section
namespace CatLib.DualModuleCategory
open CategoryTheory MonoidalCategory
set_option backward.isDefEq.respectTransparency false

universe u v
variable {k : Type*} [Field k] {C : Type*} [Category.{v} C] [FiniteMultitensorCategory k C]
    {M : Type u} [Category.{v} M] [Abelian M] [Linear k M] [FiniteAbelianCategory k M]
    [MonoidalLeftAction C M] [LinearModuleCategory C M k]
    {E : Type*} [Category* E] [FiniteMultitensorCategory k E]
    (ex : IsExactModuleAction C M) (hf : IsFaithfulModuleCategory C M)

open PairEvaluation
local notation "D" => DualModuleCategory C M k

/-- Every monoidal Deligne product with the exact dual acts on M by extending
evaluation on pairs. Its dual at M is canonically tensor equivalent to Z(C). -/
def deligneCenterEquivalence (hf : IsFaithfulModuleCategory C M) :
    letI := finiteMultitensorOfExact k ex
    letI := linearModuleCategory k ex
    ∀ (T : DeligneTensorProduct.{v,u} k C D E) [T.tensor.obj.Monoidal],
      letI := PairEvaluation.action T
      DualModuleCategory E M k ≌ Center C :=
  letI := finiteMultitensorOfExact k ex
  letI := linearModuleCategory k ex
  fun T _ =>
    letI := PairEvaluation.action T
    letI := PairEvaluation.linearModule T
    SimultaneousAction.dualCenterEquivalence T (simultaneous T) ex hf

/-- Linearity and monoidality refer to this same comparison functor. -/
theorem deligneCenterEquivalence_tensor :
    letI := finiteMultitensorOfExact k ex
    letI := linearModuleCategory k ex
    ∀ (T : DeligneTensorProduct.{v,u} k C D E) [T.tensor.obj.Monoidal],
      letI := PairEvaluation.action T
      letI := PairEvaluation.linearModule T
      let e := deligneCenterEquivalence ex hf T
      Nonempty e.functor.Monoidal ∧ e.functor.Linear k := by
  let := finiteMultitensorOfExact k ex
  let := linearModuleCategory k ex
  intro T _
  let := PairEvaluation.action T
  let := PairEvaluation.linearModule T
  let e := SimultaneousAction.dualCenterEquivalence T (simultaneous T) ex hf
  exact ⟨⟨inferInstanceAs e.functor.Monoidal⟩, inferInstanceAs (e.functor.Linear k)⟩

end CatLib.DualModuleCategory
