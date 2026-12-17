/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-12 05:29:27 +08:00
-/
module

public import CatLib.FusionCategory.Grading.PrimePowerSolvability
public import CatLib.FusionCategory.Grading.PrimeSquare
public import CatLib.FusionCategory.Grading.MaximalSymmetricGrading
public import CatLib.FusionCategory.Center.FPDimension
public import CatLib.FusionCategory.Center.RelativeInductionWeight

/-! # The center of a fusion category of prime-power dimension (EGNO 9.14.16)

The center has squared global FP dimension, and forgetting a half-braiding
preserves the individual FP dimensions. Thus the prime-power nilpotence
theorem and the maximal symmetric subcategory theorem apply to the center.
-/

@[expose] public section
noncomputable section
namespace CatLib.FusionCenter
open CategoryTheory MonoidalCategory
attribute [local instance] Abelian.hasFiniteBiproducts centerRigid FusionCategory.center fusionCategory_center
set_option backward.isDefEq.respectTransparency false

/-- Forgetting the half-braiding preserves FP dimension, so integrality
passes to the Drinfeld center. -/
theorem integral_center {k C : Type*} [Field k] [IsAlgClosed k] [CharZero k]
    [Category* C] [FusionCategory k C] (h : IsIntegralFusion (C := C) k) :
    IsIntegralFusion (C := Center C) k := by
  intro Z
  obtain ⟨n, eq⟩ := h Z.1
  exact ⟨n, (fpDim_center_underlying Z).symm.trans eq⟩

variable {C : Type*} [Category* C] [FusionCategory ℂ C]
local instance : BraidedFusionCategory ℂ (Center C) := .ofExisting ℂ _

/-- The center is nilpotent for every complex fusion category of prime-power
dimension, even without an integrality hypothesis on individual simples. -/
theorem nilpotent_center_of_primePower {p n : ℕ} (hp : p.Prime)
    (dim : fusionGlobalFPDim (C := C) ℂ = ((p ^ n : ℕ) : ℝ)) :
    IsNilpotentFusion (Center C) := by
  let := SimpleClass.fintype ℂ (Center C)
  apply nilpotent_of_primePower (n := n * 2) hp
  simp only [globalFPDim_center ℂ, dim, pow_mul, Nat.cast_pow]

/-- The symmetric subcategory needed for the center reduction in 9.14.16. -/
theorem exists_symmetric_center_of_primePower {p n : ℕ} (hp : p.Prime)
    (dim : fusionGlobalFPDim (C := C) ℂ = ((p ^ n : ℕ) : ℝ)) :
    ∃ K : ClosedSimpleClasses ℂ (Center C),
      Maximal (fun S : ClosedSimpleClasses ℂ (Center C) => S ≤ S.centralizer) K ∧
      K.centralizer.adjoint ≤ K := by
  let := SimpleClass.fintype ℂ (Center C)
  exact ClosedSimpleClasses.exists_symmetric_centralizer_adjoint (nilpotent_center_of_primePower hp dim)

/-- In the first two positive exponents, pointedness already yields
the actual group-theoretical conclusion of 9.14.16 over ℂ. -/
theorem groupTheoretical_of_prime_or_prime_square {p : ℕ} (hp : p.Prime)
    (integral : IsIntegralFusion (C := C) ℂ)
    (dim : fusionGlobalFPDim (C := C) ℂ = p ∨ fusionGlobalFPDim (C := C) ℂ = ((p ^ 2 : ℕ) : ℝ)) :
    IsGroupTheoreticalFusion ℂ C := by
  let := SimpleClass.fintype ℂ C
  apply groupTheoretical_of_pointed
  rcases dim with e | e
  · exact FusionGrading.pointed_of_prime_globalFPDim hp e
  · exact FusionGrading.pointed_of_integral_prime_square hp e integral

end CatLib.FusionCenter
