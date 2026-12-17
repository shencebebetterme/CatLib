/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-10 12:05:21 +08:00
-/
module

public import CatLib.FusionCategory.AlgebraModuleDual
public import CatLib.FusionCategory.ReverseTensor
public import CatLib.TensorCategory.Module.BimoduleComposition
public import CatLib.CategoryTheory.Linear.Transfer

/-! # The fusion category of endobimodules

Eilenberg–Watts sends P to the module functor M ↦ M ⊗_A P. In this order
the relative tensor on bimodules corresponds to diagrammatic composition,
the reverse of the composition convention on the dual fusion category.
-/

@[expose] public section
noncomputable section
namespace CatLib
open CategoryTheory MonoidalCategory MonoidalOpposite
variable (k : Type*) [Field k] {C : Type*} [Category* C] [FusionCategory k C] (A : Mon C)
local notation "D" => DualModuleCategory C (RightModules A.X) k

/-- Eilenberg–Watts as a tensor equivalence Bimod(A,A) ≃ (C*_{C_A})^rev. -/
def bimoduleDualReverseEquivalence : Bimod A A ≌ (D)ᴹᵒᵖ :=
  (tensorByBimodule.bimoduleEquivalence k A A).trans (mopMopEquivalence _).symm

instance : (bimoduleDualReverseEquivalence k A).functor.Monoidal :=
  inferInstanceAs (((tensorByBimodule.bimoduleEquivalence k A A).functor ⋙
    (mopMopEquivalence _).inverse).Monoidal)

/-- For a separable algebra A with nonzero indecomposable module category,
the actual monoidal category (Bimod(A,A), ⊗_A, A) is fusion. -/
@[instance_reducible] def bimoduleFusion [IsAlgClosed k] [Nonempty (SimpleClass (RightModules A.X))]
    (sep : IsSeparableAlgebraObject A.X) (irr : IsIndecomposableSemisimpleAction (C := C) (M := RightModules A.X)) :
    FusionCategory k (Bimod A A) := by
  letI := DualModuleCategory.algebraModuleFusion k A sep irr
  letI := FusionCategory.reverseTensor (C := D) (k := k)
  letI := (FusionCategory.reverseTensor (C := D) (k := k)).rigid
  let e := bimoduleDualReverseEquivalence k A
  letI := Preadditive.ofFullyFaithful e.fullyFaithfulFunctor
  letI := e.fullyFaithfulFunctor.additive_ofFullyFaithful
  letI := linearOfFullyFaithful k e.functor e.fullyFaithfulFunctor
  letI := linearFunctor_ofFullyFaithful k e.functor e.fullyFaithfulFunctor
  exact FusionCategory.ofMonoidalEquivalence k e

end CatLib
