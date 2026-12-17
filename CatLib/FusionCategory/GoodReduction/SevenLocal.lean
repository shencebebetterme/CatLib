/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-12 18:08:03 +08:00
-/
module

public import Mathlib.RingTheory.Localization.AtPrime.Basic
public import Mathlib.RingTheory.LocalRing.MaximalIdeal.Basic
public import Mathlib.FieldTheory.Finite.Basic
public import Mathlib.Algebra.Order.Ring.Basic

/-! # The local ring of rational numbers integral at seven -/

@[expose] public section
noncomputable section
namespace CatLib.LiftingExample

set_option maxHeartbeats 600000
scoped instance sevenPrime : Fact (Nat.Prime 7) := ⟨by decide⟩

abbrev Residue := ZMod 7

abbrev prime : Ideal ℤ := RingHom.ker (Int.castRingHom Residue)

instance prime_isPrime : prime.IsPrime := RingHom.ker_isPrime _

/-- The localization ℤ₍₇₎, with no completion. -/
abbrev Base := Localization.AtPrime prime

theorem residue_units (y : prime.primeCompl) : IsUnit (Int.castRingHom Residue y.val) :=
  isUnit_iff_ne_zero.mpr y.property

/-- The residue homomorphism has kernel exactly the maximal ideal. -/
def reduction : Base →+* Residue := IsLocalization.lift residue_units

theorem reduction_surjective : Function.Surjective reduction := by
  intro a
  refine ⟨algebraMap ℤ Base (ZMod.cast a : ℤ),?_⟩
  rw [reduction,IsLocalization.lift_eq]
  exact ZMod.intCast_zmod_cast a

theorem ker_reduction : RingHom.ker reduction = IsLocalRing.maximalIdeal Base :=
  IsLocalRing.ker_eq_maximalIdeal reduction reduction_surjective

theorem rational_units (y : prime.primeCompl) : IsUnit (Int.castRingHom ℚ y.val) := by
  have hn : y.val ≠ 0 := fun h => y.property (h.symm ▸ prime.zero_mem)
  exact isUnit_iff_ne_zero.mpr (by simpa using hn)

def inclusion : Base →+* ℚ := IsLocalization.lift rational_units

theorem inclusion_injective : Function.Injective inclusion := by
  apply (IsLocalization.lift_injective_iff (S := Base) rational_units).mpr
  intro x y
  rw [(IsLocalization.injective Base prime.primeCompl_le_nonZeroDivisors).eq_iff]
  simp

/-- No nontrivial cube root of unity exists even in ℚ. -/
theorem cube_root (x : Baseˣ) (h : x ^ 3 = 1) : x = 1 := by
  apply Units.ext
  apply inclusion_injective
  apply (show Odd 3 from ⟨1,rfl⟩).pow_injective
  dsimp only
  rw [← map_pow,show x.val ^ 3 = 1 from congrArg Units.val h]
  simp

end CatLib.LiftingExample
