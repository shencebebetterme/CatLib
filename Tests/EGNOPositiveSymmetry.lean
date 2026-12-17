/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-12 15:52:55 +08:00
-/
import CatLib.FusionCategory.Symmetric.DimensionSignsOver
import CatLib.FusionCategory.Grading.WeakSubquotients

/-! Clients for EGNO 9.8–10. The field need not be uncountable or embedded in ℂ. -/
open CatLib CategoryTheory MonoidalCategory FusionCenter

universe w
variable (k : Type w) [Field k] [IsAlgClosed k] [CharZero k]
    (C : Type*) [Category* C] [FusionCategory k C] [SymmetricCategory C]

example (pos : ∀ i : SimpleClass C, ∃ n : ℕ, symmetricDimension k i.rep = n) :
    IsTannakian k C :=
  isTannakian_iff_positive_over.mpr pos

example : ∃ p : Parity C, letI := p.koszul k; IsTannakian k C :=
  exists_tannakian_koszul k C

example (pos : IsPositiveSymmetricOver k C) :
    ∃ (F : C ⥤ FGModuleCat.{w} k) (_ : F.Braided) (_ : F.Additive) (_ : F.Linear k),
      IsTensorFunctor k F ∧ ∀ X, symmetricDimension k X = Module.finrank k (F.obj X) :=
  exists_braided_finiteFree_of_positive_over k pos

example {n : ℕ} (dim : fusionGlobalFPDim (C := C) k = n) (odd : Odd n) :
    IsTannakian k C :=
  isTannakian_of_odd_fpDim_over k dim odd

example : IsGroupTheoreticalFusion k C := groupTheoretical_of_symmetric_over k

#print axioms OperatorSystem.exists_character_of_finite_values
#print axioms OperatorSystem.CharacterOver.finite_values
#print axioms IsPositiveSymmetricOver.exists_detecting_character
#print axioms IsPositiveSymmetricOver.exists_connected_etale
#print axioms IsPositiveSymmetricOver.localModules
#print axioms isTannakian_of_proper_condensation_over
#print axioms isTannakian_iff_positive_over
#print axioms exists_parity_of_signs
#print axioms exists_positive_symmetry_over
#print axioms existsUnique_signGrading_over
#print axioms exists_tannakian_koszul
#print axioms isSuperTannakian_of_symmetric_over
#print axioms isTannakian_iff_of_dominant_over
#print axioms isTannakian_of_odd_fpDim_over
#print axioms exists_nontrivial_tannakian_of_symmetric_over
#print axioms IsPositiveSymmetricOver.isZero_free_complement
#print axioms IsPositiveSymmetricOver.exists_trivializingAlgebra
#print axioms exists_braided_finiteFree_of_positive_over
#print axioms isTannakian_iff_exists_isZero_exteriorPower_over
#print axioms groupTheoretical_of_symmetric_over
#print axioms FusionGrading.weaklyGroupTheoretical
#print axioms TensorConstituents.nilpotent_diagonal
#print axioms IsWeaklyGroupTheoreticalFusion.subcategory
#print axioms IsWeaklyGroupTheoreticalFusion.quotient_diagonal
