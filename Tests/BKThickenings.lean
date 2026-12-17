/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-13 18:00:46 +08:00
-/
import CatLib.CommutativeAlgebra.FreeThickenings
import CatLib.ConformalBlocks.CurrentDescent
import CatLib.ConformalBlocks.LogarithmicResidues
import CatLib.ConformalBlocks.Thickening
import CatLib.LieTheory.CharacterSplitting
import CatLib.LieTheory.LocallyNilpotentBasis

open CatLib CatLib.ConformalBlocks CatLib.LieTheory

example {R M : Type*} [CommRing R] [IsLocalRing R] [IsNoetherianRing R]
    [AddCommGroup M] [Module R M] [Module.Finite R M] (q : R) (hq : ¬IsUnit q)
    (h : ∀ n : ℕ, Module.Free (R ⧸ (Ideal.span {q}) ^ (n+1))
      (M ⧸ (Ideal.span {q}) ^ (n+1) • (⊤ : Submodule R M))) : Module.Free R M :=
  free_of_free_thickenings M (Ideal.span {q}) (mt Ideal.span_singleton_eq_top.mp hq) h

example {K R L M : Type*} [CommRing K] [CommRing R] [Algebra K R] [LieRing L]
    [LieAlgebra K L] [AddCommGroup M] [Module K M] [Module R M] [IsScalarTower K R M]
    [LieRingModule L M] [LieModule K L M] (q : R) (a : L → R)
    (h : ∀ (x : L) (m : M), ⁅x, q • m⁆ = q • (⁅x, m⁆ + a x • m))
    (n : ℕ) (x y : L) (v : M ⧸ thickeningRelations q a K n h) :
    ⁅⁅x,y⁆,v⁆ = ⁅x,⁅y,v⁆⁆ - ⁅y,⁅x,v⁆⁆ := lie_lie x y v

example (K : ℂ) (h : K ≠ 0) : ∃ a, chargeMultiplier a = K ∧ chargeMultiplier (-a) = K⁻¹ := by
  obtain ⟨a, rfl⟩ := (exists_chargeMultiplier_iff K).mpr h
  exact ⟨a, rfl, chargeMultiplier_neg a⟩

#print axioms free_of_free_thickenings
#print axioms coinvariants_quotient
#print axioms coinvariants_quotient_mk
#print axioms preserves_currentRelations
#print axioms currentDescent
#print axioms currentDescent_sub
#print axioms logHorizontal_turn
#print axioms logHorizontal_deriv
#print axioms graded_log_deriv
#print axioms residueSection_nonresonant
#print axioms exists_chargeMultiplier_iff
#print axioms chargeMultiplier_neg
#print axioms logAction_pow
#print axioms thickeningRelations
#print axioms regularAction_specialFiber
#print axioms sewingSum_truncate
#print axioms characterKernelEquiv
#print axioms finite_orderedPowers
#print axioms finiteDimensional_of_locallyNilpotent_basis
