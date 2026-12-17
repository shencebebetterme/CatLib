/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-12 17:29:40 +08:00
-/
import CatLib.CategoryTheory.Monoidal.SchurTransport
import CatLib.CategoryTheory.Monoidal.OddLine

open CategoryTheory CatLib Limits MonoidalCategory
variable {C : Type*} [Category* C] [MonoidalCategory C] [SymmetricCategory C]
  [Preadditive C] [MonoidalPreadditive C] (k : Type*) [Field k] [CharZero k] [Linear k C]
  {X L : C}

example [HasRightDual X] (u : OddLine L) (h : ¬ IsZero X) :
    (∀ n, symmetrizer k X n ≠ 0) ∨ (∀ n, symmetrizer k (L ⊗ X) n ≠ 0) :=
  u.split_alternative k X h

example {n : ℕ} {W : Type*} [AddCommGroup W] [Module k W] [Nontrivial W]
    (π : Representation k (Equiv.Perm (Fin n)) W)
    (h : ∀ Y : C, ∀ t : TensorPermutation.schurPoints k π X Y, t = 0)
    {D : Type*} [Category* D] [MonoidalCategory D] [SymmetricCategory D]
    [Preadditive D] [MonoidalPreadditive D] [Linear k D]
    (F : C ⥤ D) [F.Braided] [F.Additive] [F.Linear k]
    (nz : ¬ IsZero (𝟙_ D)) (P : OrthogonalLines (F.obj X) n) : False :=
  ((TensorPermutation.relation_of_zero_schurPoints k π X h).map F).bound nz P

#print axioms PermutationEigenspace.insertion_mem
#print axioms PermutationEigenspace.dichotomy
#print axioms PermutationEigenspace.positions
#print axioms InvolutiveCrossing.isZero_of_projectors
#print axioms isZero_of_tensorPower_isZero
#print axioms isZero_of_symmetrizer_antisymmetrizer
#print axioms symmetrizer_or_antisymmetrizer
#print axioms TensorPermutation.separate_adjacent
#print axioms OddLine.symmetrizer_ne_zero
#print axioms OddLine.split_alternative
#print axioms TensorPermutation.permutation_diagonal
#print axioms TensorPermutation.diagonal_coefficient
#print axioms OrthogonalLines.faithful_action
#print axioms TensorPermutation.relation_of_zero_schurPoints
#print axioms TensorPermutation.functor_action
#print axioms TensorPermutation.HasRelation.map
#print axioms TensorPermutation.HasRelation.bound
