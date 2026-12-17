/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-12 16:59:36 +08:00
-/
import CatLib.FusionCategory.Symmetric.ScalarSplitting

open CategoryTheory MonoidalCategory Limits CatLib CatLib.RightModules

example (k : Type*) [Field k] [CharZero k] {C : Type*} [Category* C]
    [MonoidalCategory C] [SymmetricCategory C] [HasCoequalizers C]
    [∀ X : C, PreservesColimitsOfSize.{0,0} (tensorLeft X)]
    [∀ X : C, PreservesColimitsOfSize.{0,0} (tensorRight X)]
    (A : C) [MonObj A] [IsCommMonObj A]
    [Abelian (LocalModules A)] [MonoidalPreadditive (LocalModules A)]
    [Linear k (LocalModules A)] [MonoidalLinear k (LocalModules A)]
    [MonoidalClosed (LocalModules A)]
    [HasProducts.{0} (LocalModules A)] [HasCoproducts.{0} (LocalModules A)]
    [HasColimitsOfShape ℕ (LocalModules A)]
    [IsFinitelyPresentable.{0} (𝟙_ (LocalModules A))]
    (X : LocalModules A) [HasRightDual X] (h : ∀ n, symmetrizer k X n ≠ 0) :
    ∃ B : CommMon (LocalModules A),
      Nonempty (CommMon.mk A ⟶ (LocalModules.ambientAlgebra A).obj B) ∧
      ¬ IsZero B.X ∧ Nonempty (Retract (regular B.X) ((rightModuleMonad B.X).free.obj X)) := by
  obtain ⟨B, nz, r⟩ := (LocalModules.symmetrizer_ne_zero_iff_extension k A X).mp h
  exact ⟨B, ⟨LocalModules.extensionMap A B⟩, nz, r⟩

#print axioms TensorGenerators.tensor_factor
#print axioms OperatorFamily.CommutingPair.generated
#print axioms exists_nonnilpotent_pair_of_dual
#print axioms EndLocalization.survives
#print axioms EndLocalization.algebra
#print axioms EndLocalization.commutative
#print axioms exists_contraction_algebra
#print axioms retract_of_contraction
#print axioms symmetrizer_ne_zero_of_regular_retract
#print axioms symmetrizer_ne_zero_iff_split
#print axioms LocalModules.symmetrizer_ne_zero_iff_extension
