/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-16 17:24:03 +08:00
-/
module

public import papers.P20261212_He_Liu_Palcoux_FibonacciHeckeA3.Impl.Flat.Verify

/-! # Signed columns for the flat connection

A column stores its coefficients in order of increasing significance,
with a bias of half a digit in each of the four channels.
-/

@[expose] public section
namespace CatLib.MoritaClassification.Flat
open AlgebraX5 AlgebraX5.Quad

structure Column where
  a : ℕ
  b : ℕ
  c : ℕ
  d : ℕ

def digit (bits i x : ℕ) : ℤ :=
  ((x >>> (bits*i) % 2^bits : ℕ) : ℤ) - (2^(bits-1) : ℕ)

theorem digit_bound (bits i x : ℕ) : |digit bits i x| ≤ ((2^bits : ℕ) : ℤ) := by
  have h := Nat.mod_lt (x >>> (bits*i)) (show 0 < 2^bits by positivity)
  have j : (2 : ℕ)^(bits-1) ≤ 2^bits := Nat.pow_le_pow_right (by decide) (by omega)
  have p : (0 : ℤ) ≤ ((2^(bits-1) : ℕ) : ℤ) := Nat.cast_nonneg _
  rw [digit,abs_le]
  omega

def Column.get (bits i : ℕ) (x : Column) : Quad :=
  ⟨digit bits i x.a,digit bits i x.b,digit bits i x.c,digit bits i x.d⟩

theorem Column.bound (bits i : ℕ) (x : Column) : (x.get bits i).Bound (2^bits) := by
  intro j
  fin_cases j
  · exact digit_bound bits i x.a
  · exact digit_bound bits i x.b
  · exact digit_bound bits i x.c
  · exact digit_bound bits i x.d

def read {a b c : ℕ} (bits : ℕ) (t : Fin c → Fin b → Column) : Block a b c :=
  ⟨fun i j k => (t k j).get bits i.val, 2^bits, fun i j k => (t k j).bound bits i.val⟩

def leg {a n : ℕ} (bits : ℕ) (t : Fin n → Column) : Block a 1 n :=
  read bits fun u _ => t u

def identity : Block 1 1 1 := ⟨fun _ _ _ => scalar 1,1,by
  intro _ _ _ j
  fin_cases j <;> decide⟩

end CatLib.MoritaClassification.Flat
