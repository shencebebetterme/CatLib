/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-10 17:36:12 +08:00
-/
import CatLib.FusionCategory.AlgebraModules

/-! # Client tests for right modules over arbitrary internal algebras

There is no braiding on the ambient category in these contexts. The operation
X ⊙ₗ M is the action of C on C_A, with no commutativity requirement on A.
-/

noncomputable section
open CatLib CategoryTheory MonoidalCategory MonoidalLeftAction Limits
open scoped MonoidalLeftAction

section Monoidal
variable {C : Type*} [Category* C] [MonoidalCategory C] (A : Mon C)

-- The free module and the action on the regular module agree.
example (X : C) : (rightModuleMonad A.X).free.obj X = X ⊙ₗ RightModules.regular A.X := rfl

example (X : C) (M : RightModules A.X) :
    ((rightModuleMonad A.X).free.obj X ⟶ M) ≃ (X ⟶ M.A) :=
  (RightModules.freeAdjunction A.X).homEquiv X M

example (X : C) (M : RightModules A.X) :
    (X ⊙ₗ M).a = (α_ X M.A A.X).hom ≫ X ◁ M.a :=
  RightModules.tensorModule_act A.X X M

-- Every module is a quotient of a translate of A_A.
example (M : RightModules A.X) : Epi (RightModules.actionMap M) := inferInstance

-- For a separable algebra it is already a retract of this translate.
example (sep : IsSeparableAlgebraObject A.X) (M : RightModules A.X) :
    Nonempty (Retract M (M.A ⊙ₗ RightModules.regular A.X)) :=
  RightModules.nonempty_freeRetract sep M
end Monoidal

section Linear
variable (k : Type*) [Semiring k] {C : Type*} [Category* C] [Preadditive C] [Linear k C]
    [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C] (A : Mon C)

example (M : RightModules A.X) : (RightModules.regular A.X ⟶ M) ≃ₗ[k] (𝟙_ C ⟶ M.A) :=
  RightModules.regularHomLinearEquiv k A.X M
end Linear

-- Finiteness uses only the right exactness of tensoring by the algebra.
example (k : Type*) [Field k] {C : Type*} [Category* C] [Abelian C] [Linear k C]
    [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C]
    [FiniteAbelianCategory k C] (A : Mon C) [PreservesFiniteColimits (tensorRight A.X)] :
    FiniteAbelianCategory k (RightModules A.X) :=
  RightModules.finiteAbelian_of_preservesFiniteColimits k A.X

section Fusion
variable (k : Type*) [Field k] {C : Type*} [Category* C] [FusionCategory k C] (A : Mon C)
local notation "RMod" => RightModules A.X

-- These structures exist independently of separability.
example : FiniteAbelianCategory k RMod := RightModules.finiteAbelian k A
example : LinearModuleCategory C RMod k := inferInstance

example (X : C) (M N : RMod) :
    (X ⟶ ModuleInternalHom.fusionObject (C := C) k M N) ≃ₗ[k] (X ⊙ₗ M ⟶ N) :=
  ModuleInternalHom.actingHomLinearEquiv k (ModuleInternalHom.fusionWitness k M N) X

example (sep : IsSeparableAlgebraObject A.X) : IsExactModuleAction C RMod :=
  RightModules.exactAction_of_separable k A.X sep

-- The reverse implication uses the characteristic-zero theorem for dual categories.
example [IsAlgClosed k] [CharZero k] (ss : ∀ M : RMod, IsFiniteSemisimple M) :
    IsSeparableAlgebraObject A.X :=
  (RightModules.separable_iff_semisimple k A).mpr ss

-- The carrier dimension does not require separability or a tensor product on RMod.
example [IsAlgClosed k] :
    IsModuleFPDimension (C := C) k (fun M : RMod => fusionFPDim k M.A) :=
  RightModules.carrier_isModuleFPDimension k A.X

variable (sep : IsSeparableAlgebraObject A.X) (dim : Module.finrank k (𝟙_ C ⟶ A.X) = 1)
include sep dim

-- Reconstruct C_A using the computed internal End of any chosen simple module.
example (i : SimpleClass RMod) :
    ModuleEquivalence C RMod (RightModules (ModuleInternalHom.fusionEnd (C := C) k i.rep).X) :=
  ModuleInternalHom.reconstructionFromSimple (RightModules.semisimple_of_fusion k sep)
    (RightModules.indecomposable_of_separable_of_finrank_one k A.X sep dim) i
    (ModuleInternalHom.fusionWitness (C := C) k i.rep)

-- The normalized module dimension scales on free modules by FPdim_C(X).
example [IsAlgClosed k] [Fintype (SimpleClass RMod)] :
    ∃ d : RMod → ℝ, IsModuleFPDimension (C := C) k d ∧
      (∑ i : SimpleClass RMod, (d i.rep) ^ 2) = fusionGlobalFPDim (C := C) k ∧
      ∀ X : C, d ((rightModuleMonad A.X).free.obj X) =
        fusionFPDim k X * d (RightModules.regular A.X) := by
  have ss := RightModules.semisimple_of_fusion k sep
  let := RightModules.finiteAbelian k A
  let := RightModules.simple_regular_of_finrank_one k A.X (ss _) dim
  let : Nonempty (SimpleClass RMod) := ⟨SimpleClass.of (RightModules.regular A.X)⟩
  have irr := RightModules.indecomposable_of_separable_of_finrank_one k A.X sep dim
  obtain ⟨d, ⟨hd, norm⟩, _⟩ := existsUnique_moduleFPDimension k irr ss
  exact ⟨d, hd, norm, fun X => hd.action X (RightModules.regular A.X)⟩
end Fusion

#print axioms IsFiniteSemisimple.isSplitEpi
#print axioms IsStableSimpleSupport.mem_iff_of_nonzero
#print axioms indecomposable_of_simple_quotients
#print axioms RightModules.carrier_isModuleFPDimension
#print axioms RightModules.actionMap_epi
#print axioms RightModules.regularHomLinearEquiv
#print axioms RightModules.regularEndLinearEquiv
#print axioms RightModules.simple_regular_of_finrank_one
#print axioms IsIndecomposableSemisimpleAction.of_simple_generator
#print axioms RightModules.indecomposable_of_simple_regular
#print axioms RightModules.indecomposable_of_separable_of_finrank_one
#print axioms RightModules.finiteAbelian_of_preservesFiniteColimits
#print axioms RightModules.finiteAbelian
#print axioms RightModules.exactAction_of_separable
#print axioms RightModules.separable_iff_semisimple
#print axioms LeftActionModules.separable_iff_semisimple
#print axioms ModuleInternalHom.fusionWitness
#print axioms ModuleInternalHom.reconstructionFromSimple
#print axioms existsUnique_moduleFPDimension
