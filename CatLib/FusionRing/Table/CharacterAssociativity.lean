/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-09 09:36:15 +08:00
-/
module

public import CatLib.FusionRing.Table.Laws
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

/-! # Detecting fusion associativity by characters -/

@[expose] public section
namespace CatLib.FusionTable

/-- A nonsingular table of multiplicative characters detects associativity of the
integral structure constants. No positivity or duality hypotheses are required. -/
theorem assoc_of_characters {k : Type*} [Field k] [CharZero k] {n : ℕ}
    (t : FusionTable n) (χ : Matrix (Fin n) (Fin n) k) (hχ : IsUnit χ)
    (hmul : ∀ i j x, χ i x * χ j x = ∑ a, (t i j a : k) * χ a x) (i j l m : Fin n) :
    ∑ a, t i j a * t a l m = ∑ a, t j l a * t i a m := by
  let left (b : Fin n) : k := ∑ a, (t i j a : k) * t a l b
  let right (b : Fin n) : k := ∑ a, (t j l a : k) * t i a b
  have he : χ.vecMul left = χ.vecMul right := by
    funext x
    change (∑ b, left b * χ b x) = ∑ b, right b * χ b x
    simp only [left, right, Finset.sum_mul, mul_assoc]
    rw [Finset.sum_comm, Finset.sum_comm (s := Finset.univ) (t := Finset.univ)
      (f := fun b a => (t j l a : k) * (t i a b * χ b x))]
    simp_rw [← Finset.mul_sum, ← hmul]
    calc
      _ = (∑ a, (t i j a : k) * χ a x) * χ l x := by simp [Finset.sum_mul, mul_assoc]
      _ = χ i x * (∑ a, (t j l a : k) * χ a x) := by rw [← hmul, ← hmul, mul_assoc]
      _ = _ := by rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ => mul_left_comm ..
  have h := congrFun (Matrix.vecMul_injective_of_isUnit hχ he) m
  change (∑ a, (t i j a : k) * t a l m) = ∑ a, (t j l a : k) * t i a m at h
  exact_mod_cast h

end CatLib.FusionTable
