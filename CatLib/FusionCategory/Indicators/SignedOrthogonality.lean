/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 06:44:22 +08:00
-/
module

public import CatLib.FusionCategory.Indicators.SignedWeight

/-! # Character inversion and the signed indicator norm

The coefficient of the unit in a product of two basis vectors gives
orthogonality of the character columns. When every character is fixed
by duality the simple lifts are self-dual and the signed indicator class
has squared length equal to the rank, as used in Palcoux,
*Grothendieck rings of rank 5*, §6.3.
-/

@[expose] public section
noncomputable section
namespace CatLib.IntrinsicSphericalization
open CategoryTheory MonoidalCategory FusionCenter CharacterProjector InducedUnit
open BalancedCover CentralInvolution CongruenceProjection IntermediateField
open scoped Classical CatLib.BalancedCover.Cover ComplexConjugate
attribute [local instance] Abelian.hasFiniteBiproducts centerRigid
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 760000

variable (C : Type*) [Category* C] [FusionCategory ℂ C] [Fintype (SimpleClass C)]
local notation "I" => SimpleClass C
local notation "D" => Cover C
local notation "R" => signedGrothendieckRing C
local notation "H" => (R →+* ℂ)
local notation "Q" => quotientMap (signClass C + 1)
local notation "B" => signedGrothendieckBasis C
local notation "f" => signedQuotientCodegree C
local notation "u" => (fusionUnitClass (C := C) ℂ)
local notation "P" => coverPivotal C
local notation "hs" => coverPivotal_spherical C
local notation "K" => dimensionField C
local notation "G" => (dimensionField C ≃ₐ[ℚ] dimensionField C)
local notation "σ" => dimensionFieldLift C
local notation "e" => signedDimensionCharacter C
local notation "E" => f (e)

variable [Fintype (signedGrothendieckRing C →+* ℂ)]
    (full : Fintype.card (signedGrothendieckRing C →+* ℂ) = Fintype.card (SimpleClass C))
    (dual : ∀ (χ : signedGrothendieckRing C →+* ℂ) (i : SimpleClass C),
      χ (signedGrothendieckBasis C (fusionDualClass ℂ i)) = χ (signedGrothendieckBasis C i))

include full in
theorem signed_column_pair (i j : I) :
    ∑ χ : H, χ ((B) i) * χ ((B) j) / f χ = if fusionDualClass ℂ i = j then 1 else 0 := by
  have pair : signedCoefficient C i j u = if fusionDualClass ℂ i = j then 1 else 0 :=
    (signed_symmetries C (pairDual:=fusionDualClass ℂ) (Equiv.refl I) rfl
      (fun _ => rfl)).pairing i j
  have val : (B).repr ((B) i * (B) j) u = signedCoefficient C i j u := by
    simp only [signedGrothendieckBasis_mul, map_sum, map_smul, Module.Basis.repr_self,
      Finsupp.finsetSum_apply, Finsupp.smul_apply, Finsupp.single_apply]
    simp
  simp_rw [← map_mul]
  rw [signed_unit_column C full, val, pair]
  split <;> simp

include full dual

theorem signed_column_self_dual (i : I) : fusionDualClass ℂ i = i := by
  have h := signed_column_pair C full i (fusionDualClass ℂ i)
  simp only [dual, ite_true] at h
  rw [signed_column_pair C full] at h
  split at h
  · assumption
  · exact (zero_ne_one h).elim

theorem signedIndicatorCoefficient_sign (i : I) :
    signedIndicatorCoefficient C i = 1 ∨ signedIndicatorCoefficient C i = -1 := by
  have fixed : fusionDualClass ℂ (positiveClass C i) = positiveClass C i := by
    rw [positiveClass_dual, signed_column_self_dual C full dual]
  let h : (positiveClass C i).rep ≅ ((positiveClass C i).repᘁ : D) :=
    eqToIso (congrArg SimpleClass.rep fixed.symm) ≪≫ fusionDualClassRepIso ℂ _
  have sign := secondIndicator_selfDual (P) _ h
  rw [← signedIndicatorCoefficient_val] at sign
  exact_mod_cast sign

local notation "ν" => signedIndicatorCoefficient C
local notation "z" => signedIndicatorClass C

theorem signedIndicatorClass_inverse (j : I) :
    ∑ χ : H, χ z * χ ((B) j) / f χ = (ν j:ℂ) := by
  have term (χ : H) : χ z * χ ((B) j) / f χ =
      ∑ i : I, (ν i:ℂ) * (χ ((B) i) * χ ((B) j) / f χ) := by
    rw [signedIndicatorClass_eval, Finset.sum_mul, Finset.sum_div]
    exact Finset.sum_congr rfl fun i _ => by ring
  simp only [term]
  rw [Finset.sum_comm]
  simp [← Finset.mul_sum, signed_column_pair C full, signed_column_self_dual C full dual]

theorem signedIndicatorClass_parseval :
    ∑ χ : H, χ z ^ 2 / f χ = Fintype.card I := by
  have term (χ : H) : χ z ^ 2 / f χ =
      ∑ i : I, (ν i:ℂ) * (χ z * χ ((B) i) / f χ) := by
    rw [sq]
    nth_rw 2 [signedIndicatorClass_eval]
    rw [Finset.mul_sum, Finset.sum_div]
    exact Finset.sum_congr rfl fun i _ => by ring
  simp only [term]
  rw [Finset.sum_comm]
  have sq (i : I) : (ν i:ℂ) * ν i = 1 := by
    rcases signedIndicatorCoefficient_sign C full dual i with h | h <;> simp [h]
  simp [← Finset.mul_sum, signedIndicatorClass_inverse C full dual, sq]

/-- For an integral row its value on the signed indicator class and its
codegree agree modulo two. -/
theorem signedIndicatorClass_parity (χ : H)
    (int : ∀ i : I, ∃ a : ℤ, χ ((B) i) = a) :
    ∃ k : ℤ, χ z = f χ + 2 * k := by
  choose t eq using int
  have even : (2 : ℤ) ∣ ∑ i, (ν i * t i - t i ^ 2) := by
    rw [← show ((2:ℕ):ℤ) = 2 by rfl, ← ZMod.intCast_zmod_eq_zero_iff_dvd, Int.cast_sum]
    refine Finset.sum_eq_zero fun i _ => ?_
    have a : (ν i:ZMod 2) = 1 := by
      rcases signedIndicatorCoefficient_sign C full dual i with h | h <;>
        simp [h, ZMod.neg_eq_self_mod_two]
    simp [a, show ∀ t : ZMod 2, t^2 = t by decide]
  obtain ⟨k, hk⟩ := even
  refine ⟨k, ?_⟩
  have h := congrArg (fun a : ℤ => (a:ℂ)) hk
  simp only [Int.cast_sum, Int.cast_sub, Int.cast_mul, Int.cast_pow, Int.cast_ofNat,
    Finset.sum_sub_distrib] at h
  rw [signedIndicatorClass_eval, signedQuotientCodegree]
  simp only [dual, eq, ← sq]
  exact sub_eq_iff_eq_add'.mp h

end CatLib.IntrinsicSphericalization
