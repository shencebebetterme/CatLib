/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-12 16:23:10 +08:00
-/
import CatLib.TensorCategory.SchurGrowth

noncomputable section
open CategoryTheory Limits CatLib CatLib.RectangularTableau

variable (k : Type*) [Field k] [CharZero k] (m n : ℕ)

example : Representation.IsIrreducible (rep k m n) := by infer_instance

example {C : Type*} [Category* C] [MonoidalCategory C] [SymmetricCategory C]
    [Abelian C] [Linear k C] (X Y : C) :
    invariants k m n X Y ≃ₗ[k] (Y ⟶ (schur k m n).obj X) :=
  invariantsHom k m n X Y

example {C : Type*} [Category* C] [MonoidalCategory C] [SymmetricCategory C]
    [Abelian C] [Linear k C] [LocallyFinite k C] [IsAlgClosed k]
    (h : HasSubexponentialGrowth C) (X : C) :
    ∃ d : ℕ, 0 < d ∧ IsZero ((schur k d d).obj X) :=
  h.exists_square_schur_isZero k X

#print axioms AdjacentRelations.extension_transposition
#print axioms AdjacentRelations.hom_ext
#print axioms InvolutiveCrossing.permutationAction_adjacent
#print axioms TensorPermutation.action_natural
#print axioms shape_parts
#print axioms young_ne_zero
#print axioms sandwich_linear
#print axioms specht_simple
#print axioms projector_idem
#print axioms rep_irreducible
#print axioms self_dual
#print axioms diagonal_collision
#print axioms factorial_le_finrank
#print axioms schur
#print axioms invariantsHom
#print axioms invariantsHom_pre
#print axioms invariantsHom_post
#print axioms HasSubexponentialGrowth.eventually_young_eq_zero
#print axioms HasSubexponentialGrowth.eventually_square_schur_isZero
#print axioms HasSubexponentialGrowth.exists_square_schur_isZero
#print axioms HasSubexponentialGrowth.exists_square_invariants_zero
