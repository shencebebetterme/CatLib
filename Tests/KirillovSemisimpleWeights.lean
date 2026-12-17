/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-13 16:44:46 +08:00
-/
import CatLib.LieTheory.CompleteReducibility
import CatLib.LieTheory.HighestWeight.Casimir
import CatLib.LieTheory.KillingSign
import CatLib.LieTheory.Reductive
import CatLib.LieTheory.RootSystem.Classical

open CatLib.LieTheory LieAlgebra Module
open scoped TensorProduct

example {L : Type*} [LieRing L] [LieAlgebra ℝ L] [FiniteDimensional ℝ L]
    (hp : ∀ x : L, x ≠ 0 → 0 < killingForm ℝ L x x) (x : L) : x = 0 := by
  have := subsingleton_of_posDef_killingForm hp
  exact Subsingleton.elim x 0

section
variable {K L M : Type*} [Field K] [CharZero K] [LieRing L] [LieAlgebra K L]
    [FiniteDimensional K L] [AddCommGroup M] [Module K M] [LieRingModule L M]
    [LieModule K L M] [FiniteDimensional K M]

example [IsSemisimple K L] (f : L →ₗ[K] M) (hf : LieModule.Cohomology.d₁₂ K L M f = 0) :
    ∃ m, ∀ x, f x = ⁅x, m⁆ := firstWhiteheadLemma K L M f hf

example [IsAlgClosed K] [IsSimple K L] (B : LinearMap.BilinForm K L) (hB : B.lieInvariant L) :
    ∃ c : K, B = c • killingForm K L := invariantForm_eq_smul_killingForm B hB

example (x y : L) :
    (2 : K)⁻¹ • (envelopingProduct (x ⊗ₜ[K] y + y ⊗ₜ[K] x) +
      envelopingProduct (y ⊗ₜ[K] x + x ⊗ₜ[K] y)) =
       UniversalEnvelopingAlgebra.ι K x * UniversalEnvelopingAlgebra.ι K y +
       UniversalEnvelopingAlgebra.ι K y * UniversalEnvelopingAlgebra.ι K x := by
  have hs : TensorProduct.comm K L L (x ⊗ₜ[K] y + y ⊗ₜ[K] x) = x ⊗ₜ[K] y + y ⊗ₜ[K] x := by
    simp [add_comm]
  simpa only [map_add, TensorProduct.comm_tmul, envelopingProduct_tmul] using
    quadraticSymmetrization_eq_product _ hs

example {h e f : L} (s : IsSl2Triple h e f) {v : M} (hv : s.HasPrimitiveVectorWith v (2 : K)) :
    ⁅e, ⁅f, v⁆⁆ + ⁅f, ⁅e, v⁆⁆ + (2 : K)⁻¹ • ⁅h, ⁅h, v⁆⁆ = (4 : K) • v := by
  rw [slTwo_casimir_act_highest s hv]
  norm_num

example (b : Basis (Fin 2) K L) (B : LinearMap.BilinForm K L)
    (hB : B.Nondegenerate) (h₂ : ((2 : K) • B).Nondegenerate) :
    (2 : K) • casimirOfBasis (2 • B) h₂ b = casimirOfBasis B hB b :=
  smul_casimirOfBasis 2 B hB h₂ b

example : finrank K (tracelessDiagonal K (Fin 4)) = 3 := by
  simp [finrank_tracelessDiagonal]

example [IsAlgClosed K] (H : LieSubalgebra K L) (ht : IsToral H)
    (B : LinearMap.BilinForm K L) (hB : B.lieInvariant H) (hn : B.Nondegenerate)
    (hs : B.IsSymm) (α : H → K) :
    (B.compl₁₂ (LieModule.weightSpace L α).toSubmodule.subtype
      (LieModule.weightSpace L (-α)).toSubmodule.subtype).IsPerfPair :=
  perfectPair_opposite_weightSpaces (toral_iSup_weightSpace H ht) B hB hn hs α
end

example (σ : Equiv.Perm (Fin 3)) :
    ¬ ∀ i j : Fin 3, i ≠ j →
      (Pi.single (σ i) (1 : ℤ) - Pi.single (σ j) 1 : Fin 3 → ℤ) =
      -(Pi.single i 1 - Pi.single j 1) :=
  typeA_negation_not_permutation 0 1 2 (by decide) (by decide) (by decide) σ

-- The complementary ideal realizes the adjoint quotient internally.
example (K L : Type*) [Field K] [CharZero K] [LieRing L] [LieAlgebra K L]
    [FiniteDimensional K L] [LieAlgebra.HasCentralRadical K L] :
    ∃ J : LieIdeal K L, LieAlgebra.IsSemisimple K J ∧
      Nonempty (J ≃ₗ⁅K⁆ (L ⧸ LieAlgebra.center K L)) := by
  obtain ⟨J, h, hs⟩ := CatLib.LieTheory.exists_semisimple_complement_center K L
  exact ⟨J, hs, ⟨CatLib.LieTheory.complementEquivQuotient _ _ h⟩⟩

#print axioms CatLib.LieTheory.firstWhiteheadLemma
#print axioms CatLib.LieTheory.subsingleton_of_posDef_killingForm
#print axioms CatLib.LieTheory.exists_semisimple_complement_center
