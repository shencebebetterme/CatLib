/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-23 01:42:06 +08:00
-/
module

public import Mathlib.Data.Int.Basic

/-! # Normalization of eight integral coordinates for kernel computations

A tower of three quadratic extensions uses the same coordinate layout
for different defining relations. The normalization evaluates the integers
once before the formulas for multiplication distribute over their sums.
-/

@[expose] public section
namespace CatLib.FusionMultiplicity.IntegerCoordinates

abbrev K := ℤ × ℤ
abbrev L := K × K
abbrev R := L × L

/- Evaluating coordinates before distributing a product lets the kernel
reuse equal scalar products from different paths in the pentagon. -/
def canonicalNat {α : Type} (n : ℕ) (f : ℕ → α) := match n with
  | 0 => f 0
  | i+1 => f (i+1)

def canonicalInt {α : Type} (n : ℤ) (f : ℤ → α) := match n with
  | .ofNat n => canonicalNat n fun x => f (.ofNat x)
  | .negSucc n => canonicalNat n fun x => f (.negSucc x)

def withK {α : Type} (x : K) (f : K → α) := canonicalInt x.1 fun a => canonicalInt x.2 fun b => f (a,b)
def withL {α : Type} (x : L) (f : L → α) := withK x.1 fun a => withK x.2 fun b => f (a,b)
def withR {α : Type} (x : R) (f : R → α) := withL x.1 fun a => withL x.2 fun b => f (a,b)

theorem withR_apply {α : Type} (x : R) (f : R → α) : withR x f = f x := by
  have hn (n : ℕ) (g : ℕ → α) : canonicalNat n g = g n := by cases n <;> rfl
  have hi (n : ℤ) (g : ℤ → α) : canonicalInt n g = g n := by
    cases n <;> simp [canonicalInt,hn]
  simp only [withR,withL,withK,hi]

end CatLib.FusionMultiplicity.IntegerCoordinates
