/-
Copyright (c) 2027 shence.
Authors: shence
Created: 2027-01-01 01:56:33 +08:00
-/
module
public import CatLib.FusionCategory.Frobenius.SemilinearNorm
public import CatLib.FusionCategory.GoodReduction.VacuumNorm
public import CatLib.FusionCategory.Finiteness.NumberFieldForm

/-! # Frobenius divisibility over the field of definition

The product of the two vacuum entries realizes the inverse squared norm
of a specified line. The same recoupling matrices can be evaluated in
the original field and in the complex numbers.
-/

@[expose] public section
noncomputable section
namespace CatLib.Frobenius.Fields
open CategoryTheory MonoidalCategory FusionCenter
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 950000


open FusionMultiplicity

variable {K k : Type} [Field K] [Field k] [IsAlgClosed k]
    {I M : Type} [Fintype I] [DecidableEq I] [Fintype M] [DecidableEq M]
    {N : Rules I M}

/-- The label in the vacuum formula is the original simple label. -/
theorem norm_line (P : N.RigidForm k) (i : I) :
    letI := P.rigid
    let e : I ≃ SimpleClass P.Space := GradedVec.simpleClassEquiv k
    squaredNorm k (e i).rep = (P.inverseNorm i)⁻¹ := by
  let := P.rigid
  let := P.fusion
  let X := P.line i
  let Y := P.line (P.dual i)
  let : Simple X := GradedVec.simple_line k i
  let A : ExactPairing X Y := P.pairing i (P.dual i) rfl
  let B : ExactPairing Y X := P.pairing (P.dual i) i (P.invol i).symm
  let e : I ≃ SimpleClass P.Space := GradedVec.simpleClassEquiv k
  let s := simpleDoubleDualIso k (e i)
  exact (squaredNorm_eq_of_scalar k s).trans
    ((pairingNorm_eq_of_iso k A B (SimpleClass.repOfIso X) s).symm.trans (P.pairing_norm i))

/-- For a split recoupling the test descends to the coefficient field. -/
theorem recoupling_iff (P : N.RigidForm K) (f : K →+* k) :
    letI := (P.map f).fusion
    NormDivisibility k (P.map f).Space ↔
      ∀ i, IsIntegral ℤ ((∑ j, (P.inverseNorm j)⁻¹) ^ 2 / (P.inverseNorm i)⁻¹) := by
  let := (P.map f).fusion
  let e : I ≃ SimpleClass (P.map f).Space := GradedVec.simpleClassEquiv k
  apply presentation_iff _ f e
  intro i
  rw [norm_line (P.map f), P.inverseNorm_map, map_inv₀]

/-- Transfer Theorem 1.1 through a number-field form in the standard universes. -/
theorem small_of_complex
    (h : ∀ (A : Type 1) [Category.{0} A] [FusionCategory ℂ A], NormDivisibility ℂ A)
    (k : Type) [Field k] [IsAlgClosed k] [CharZero k]
    (C : Type*) [Category.{0} C] [FusionCategory k C] : NormDivisibility k C := by
  obtain ⟨K, nf, _, _, _, P, E, lin, ⟨mon⟩⟩ := FusionCategory.exists_numberField_form k C
  let f : K →ₐ[ℚ] ℂ := IsAlgClosed.lift
  let := (P.map (algebraMap K k)).fusion
  let := (P.map f.toRingHom).fusion
  exact (equivalence_iff E).mpr ((recoupling_iff P (algebraMap K k)).mpr
    ((recoupling_iff P f.toRingHom).mp (h _)))

/-- The standard model removes the bound on the size of the morphism spaces. -/
theorem resized_of_complex
    (h : ∀ (A : Type 1) [Category.{0} A] [FusionCategory ℂ A], NormDivisibility ℂ A)
    (k : Type) [Field k] [IsAlgClosed k] [CharZero k]
    (C : Type*) [Category* C] [FusionCategory k C] : NormDivisibility k C := by
  obtain ⟨A, cat, fus, E, lin, ⟨mon⟩⟩ := FusionCategory.exists_standard_model k C
  exact (equivalence_iff E).mp (small_of_complex h k A)

end CatLib.Frobenius.Fields
