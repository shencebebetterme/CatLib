/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-12 16:14:27 +08:00
-/
import CatLib.FusionCategory.Grading.PrimeSquareTransfer

open CatLib CategoryTheory
open scoped Classical

variable (k : Type) [Field k] [CharZero k] [IsAlgClosed k] (C : Type*) [CategoryTheory.Category.{0} C]
    [FusionCategory k C] {p n : ℕ} (hp : p.Prime)
include hp

example [Fintype (SimpleClass C)] (hn : n ≠ 0)
    (dim : fusionGlobalFPDim (C := C) k = ((p^n : ℕ) : ℝ)) :
    ∃ q : FusionGrading k C (Multiplicative (ZMod p)), Function.Surjective q.degree :=
  FusionGrading.exists_prime_grading_of_charZero k hp hn dim

example (dim : fusionGlobalFPDim (C := C) k = ((p^n : ℕ) : ℝ)) : IsNilpotentFusion C :=
  nilpotent_of_primePower_of_charZero k hp dim

example (dim : fusionGlobalFPDim (C := C) k = (p : ℝ)) :
    ∃ (ω : Multiplicative (ZMod p) → Multiplicative (ZMod p) → Multiplicative (ZMod p) → kˣ)
      (hω : IsAssociatorCocycle ω) (E : TwistedGradedVec ω hω ≌ C),
      E.functor.Linear k ∧ Nonempty E.functor.Monoidal :=
  PointedFusionCategory.primePresentation_of_charZero k hp dim

open TambaraYamagami in
example (dim : fusionGlobalFPDim (C := C) k = ((p^2 : ℕ) : ℝ)) :
    IsPointedTensorCategory (C := C) ∨
      (p = 2 ∧ ∃ (q : k) (hq : IsPrimitiveRoot q 8)
        (E : C ≌ TambaraYamagami.Category (isingPairing k) (isingTau q hq)),
        Nonempty E.functor.Monoidal ∧ E.functor.Linear k) :=
  FusionGrading.prime_square_classification_of_charZero k hp dim

#print axioms FusionCategory.exists_complex_simpleClasses
#print axioms FusionGrading.exists_prime_grading_of_charZero
#print axioms FusionGrading.pointed_of_prime_globalFPDim_of_charZero
#print axioms PointedFusionCategory.primePresentation_of_charZero
#print axioms cyclicallyNilpotent_of_primePower_of_charZero
#print axioms nilpotent_of_primePower_of_charZero
#print axioms solvable_of_primePower_of_charZero
#print axioms TambaraYamagami.eq_isingPairing
#print axioms TambaraYamagami.exists_isingTau
#print axioms TambaraYamagami.ising_equivalent_iff
#print axioms FusionGrading.simple_sq_of_prime_square_of_charZero
#print axioms FusionGrading.pointed_of_odd_prime_square_of_charZero
#print axioms FusionGrading.isingTable_of_four_nonpointed
#print axioms FusionGrading.prime_square_classification_of_charZero
