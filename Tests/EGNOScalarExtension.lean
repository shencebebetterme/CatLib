/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-12 16:13:00 +08:00
-/
import CatLib.FusionCategory.Symmetric.EtaleSplitting
import CatLib.FusionCategory.Symmetric.FullRank

/-! EGNO 9.10.8–10. The object in 9.10.9 may have an odd part. -/
open CatLib CategoryTheory MonoidalCategory Limits FusionCenter
attribute [local instance] Abelian.hasFiniteBiproducts
variable (k : Type*) [Field k] [IsAlgClosed k] [CharZero k]
  {C : Type*} [Category* C] [FusionCategory k C] [SymmetricCategory C]

example (X : C) (h : ∀ n, symmetrizer k X n ≠ 0) :
    ∃ (A : C) (_ : MonObj A) (_ : IsConnectedEtaleAlgebraObject k A),
      Nonempty (Retract ((rightModuleMonad A).free.obj (𝟙_ C)) ((rightModuleMonad A).free.obj X)) :=
  (symmetrizer_ne_zero_iff_etale_split k X).mp h

example (X : C) {d : ℕ} (dim : symmetricDimension k X = d) :
    ∃ (A : C) (_ : MonObj A) (_ : IsConnectedEtaleAlgebraObject k A) (N : RightModules A),
      Nonempty ((rightModuleMonad A).free.obj X ≅
        (⨁ fun _ : Fin d => (rightModuleMonad A).free.obj (𝟙_ C)) ⊞ N) :=
  exists_free_summands_of_dimension k X dim le_rfl

example {D : Type*} [Category* D] [MonoidalCategory D] [SymmetricCategory D]
    [Preadditive D] [MonoidalPreadditive D] [HasFiniteBiproducts D] [HasBinaryBiproducts D]
    (pos : IsPositiveSymmetricOver k C) (F : C ⥤ D) [F.Additive] [F.Braided]
    {X : C} {d : ℕ} (dim : symmetricDimension k X = d) {N : D}
    (e : F.obj X ≅ (⨁ fun _ : Fin d => 𝟙_ D) ⊞ N) : IsZero N :=
  pos.isZero_after_extension F dim e

#print axioms AlternatingPower.symmetrizer_ne_zero_after_split
#print axioms Parity.symmetrizer_zero_of_odd
#print axioms symmetrizer_ne_zero_iff_etale_split
#print axioms Parity.even_retract
#print axioms RightModules.freeMapIso
#print axioms IsTannakian.split_retract
#print axioms exists_free_summands_of_dimension
#print axioms AlternatingPower.functor_natural
#print axioms AlternatingPower.lower
#print axioms AlternatingPower.isZero_complement
#print axioms IsPositiveSymmetricOver.alt_map_eq_zero
#print axioms IsPositiveSymmetricOver.isZero_after_extension
#print axioms IsPositiveSymmetricOver.isZero_free_complement_in
