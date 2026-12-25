/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-25 13:53:13 +08:00
-/
module

public import CatLib.CategoryTheory.Linear.ModuleObjects.Diagonal.Bar.Residual.Free
public import Mathlib.Algebra.Module.LinearMap.Defs
public import Mathlib.LinearAlgebra.Finsupp.LSum


/-! # Separating the successive conjugates of a letter

Act on the integers by translation for the invertible letter and by
the constant zero map for the other one. The successive conjugates act
as distinct constant maps.
-/

@[expose] public section
noncomputable section
namespace CatLib.ModuleObjects.Diagonal.Bar.Residual
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000

universe u v
open Multiplicative
variable {k : Type u} [CommRing k]

open Monoid.Coprod

/-- Powers of the unit act on the integers by translation. -/
def translations : Multiplicative ℤ →* Function.End ℤ where
  toFun n := fun i => n.toAdd + i
  map_one' := funext fun _ => Int.zero_add _
  map_mul' m n := funext fun i => Int.add_assoc m.toAdd n.toAdd i

def readWord : Words →* Function.End ℤ :=
  lift translations (powersHom _ (fun _ => (0 : ℤ)))

theorem read_shift (n : ℤ) (i : ℤ) : readWord (shift (ofAdd n)) i = n + i := rfl

theorem read_letter (i : ℤ) : readWord letter i = 0 := by
  have h : readWord letter = (fun _ => (0 : ℤ)) := by
    simp [readWord, letter]
  rw [h]

def letters : ℕ → Words
  | 0 => letter
  | n+1 => shift (ofAdd 1) * letters n * shift (ofAdd (-1))

theorem read_letters (n : ℕ) (i : ℤ) : readWord (letters n) i = n := by
  induction n generalizing i with
  | zero => exact read_letter i
  | succ n ih =>
    rw [letters, map_mul, map_mul]
    change 1 + readWord (letters n) (-1 + i) = _
    rw [ih, Nat.cast_succ, add_comm]

theorem letters_injective : Function.Injective letters := by
  intro i j e
  have p := congrArg (fun w => readWord w 0) e
  simp only [read_letters, Nat.cast_inj] at p
  exact p

variable (k)

/-- Read a coefficient in the word basis. -/
def coefficient (i : ℕ) : Free k →ₗ[k] k :=
  (Finsupp.lapply (letters i)).comp
    (MonoidAlgebra.coeffLinearEquiv (S := k) k).toLinearMap

theorem coefficient_word (i j : ℕ) :
    coefficient k i (word k (letters j)) = if j = i then 1 else 0 := by
  classical
  change Finsupp.single (letters j) (1 : k) (letters i) = _
  simp [Finsupp.single_apply, letters_injective.eq_iff]

end CatLib.ModuleObjects.Diagonal.Bar.Residual
