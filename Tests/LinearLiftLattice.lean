/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-27 15:50:43 +08:00
-/
import CatLib.Modular.PrimePowerLift
import CatLib.Modular.ReductionLevel

/-! # Clients of the integral torus action and reduction tower -/

open CatLib CatLib.FusionCenter Matrix Module
open scoped NumberField MatrixGroups

section

variable {R M ι G : Type*} [CommRing R] [AddCommGroup M] [Module R M]
    (b : Basis ι R M) (I : Ideal R) [Group G] (ρ : G →* (M ≃ₗ[R] M))

example (g : G) (i : ι) :
    ρ.modIdeal I g (b.modIdeal I i) = Submodule.Quotient.mk (ρ g (b i)) := by simp

example {m n : ℕ} (h : m ≤ n) (g : G) (x : M ⧸ (I ^ n • ⊤ : Submodule R M)) :
    Submodule.factorPow I M h (ρ.modIdeal (I ^ n) g x) =
      ρ.modIdeal (I ^ m) g (Submodule.factorPow I M h x) :=
  ρ.factor_modIdeal (Ideal.pow_le_pow_right h) g x

end

section
variable {K : Type*} [Field K] [NumberField K] {p : ℕ} [Fact p.Prime]
    [hc : IsCyclotomicExtension {p} ℚ K] {ζ : K} (hζ : IsPrimitiveRoot ζ p)

example : Nonempty (𝓞 K ⧸ Ideal.span {1 - hζ.toInteger} ≃+* ZMod p) := by
  have : IsCyclotomicExtension {p ^ (0+1)} ℚ K := by simpa using hc
  have hz : IsPrimitiveRoot ζ (p ^ (0+1)) := by simpa using hζ
  exact hz.residue_one_sub.2

end

#print axioms MonoidHom.finite_reduction
#print axioms MonoidHom.cyclotomic_reduction
#print axioms MonoidHom.eventually_ker_modIdeal_pow
#print axioms Module.basis_baseChange_semilocal
#print axioms Submodule.basis_of_denominator
#print axioms IsPrimitiveRoot.residue_one_sub
#print axioms scaledChannelPairing_symm
#print axioms ribbon_linearLift_integral_model
#print axioms ribbon_linearLift_mem_integralAway
#print axioms ribbon_linearLift_free_of_prime_power
#print axioms ribbon_linearLift_reduction_level
