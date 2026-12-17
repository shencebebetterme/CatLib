/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-11 11:49:20 +08:00
-/
import CatLib.FusionCategory.Finiteness.ModuleTables

/-! # Clients of the action-table bound and its categorical realization -/

open CategoryTheory CatLib MonoidalCategory
open scoped MonoidalLeftAction

variable {ι A : Type*} [Ring A] [Fintype ι] {B : BasedRingData ι A}
variable (k : Type*) [Field k] [IsAlgClosed k] {C M : Type*} [Category* C] [Category* M]
    [FusionCategory k C] [Abelian M] [Linear k M] [MonoidalLeftAction C M]
    [LinearModuleCategory C M k] (Q : Categorification B k C)

/-- The finite search space depends only on `B`, even when `C` and `M` vary. -/
example : Finite (PositiveModuleBasis.BoundedActionTable B.toPositiveBasis) :=
  PositiveModuleBasis.finite_action_tables _

example (ss : ∀ m : M, IsFiniteSemisimple m)
    (irr : IsIndecomposableSemisimpleAction (C := C) (M := M)) :
    ∃ T : PositiveModuleBasis.BoundedActionTable B.toPositiveBasis,
      ∃ e : SimpleClass M ≃ Fin T.1.val, ∀ i s t,
        Module.finrank k (t.rep ⟶ (Q.indices i).rep ⊙ₗ s.rep) = (T.2 i (e t) (e s)).val :=
  Categorification.exists_bounded_module_table k Q irr ss

example (ss : ∀ m : M, IsFiniteSemisimple m) (X : C) :
    moduleActionMatrix (M := M) k (Xᘁ) = (moduleActionMatrix (M := M) k X).transpose :=
  moduleActionMatrix_rightDual k ss X

example [Fintype (SimpleClass M)] [Fintype (SimpleClass C)]
    (ss : ∀ m : M, IsFiniteSemisimple m) (X Y : C) :
    moduleActionRepresentation k ss (GrothendieckRing.of (X ⊗ Y)) =
      moduleActionMatrix (M := M) k X * moduleActionMatrix (M := M) k Y := by
  rw [moduleActionRepresentation_of, moduleActionMatrix_tensor k ss]

#print axioms BasedRingData.dual_embedding
#print axioms ModuleEquivalence.moduleActionMatrix_map
#print axioms moduleActionRepresentation_of
#print axioms moduleActionMatrix_rightDual
#print axioms Categorification.positiveActionBasis_isBased
#print axioms Categorification.stable_iff
#print axioms Categorification.irreducible_iff
#print axioms Categorification.exists_bounded_module_table
#print axioms PositiveModuleBasis.based_equiv_of_same_table
#print axioms PositiveModuleBasis.finite_action_tables
