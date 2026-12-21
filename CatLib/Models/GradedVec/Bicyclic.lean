/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-22 02:05:42 +08:00
-/
module

public import Mathlib.Data.ZMod.Basic
public import Mathlib.Tactic.FinCases

/-! # The bicyclic monoid and its parity grading -/
@[expose] public section
namespace CatLib

/-- The normal form q^i p^j, where p q = 1. -/
@[ext] structure Bicyclic where
  i : ℕ
  j : ℕ
deriving DecidableEq

namespace Bicyclic

instance : One Bicyclic := ⟨⟨0,0⟩⟩
instance : Mul Bicyclic := ⟨fun a b => ⟨a.i + (b.i - a.j), b.j + (a.j - b.i)⟩⟩

@[simp] theorem one_i : (1 : Bicyclic).i = 0 := rfl
@[simp] theorem one_j : (1 : Bicyclic).j = 0 := rfl
@[simp] theorem mul_i (a b : Bicyclic) : (a*b).i = a.i + (b.i - a.j) := rfl
@[simp] theorem mul_j (a b : Bicyclic) : (a*b).j = b.j + (a.j - b.i) := rfl

instance : Monoid Bicyclic where
  one_mul a := by ext <;> simp
  mul_one a := by ext <;> simp
  mul_assoc a b c := by ext <;> simp only [mul_i,mul_j] <;> omega

def p : Bicyclic := ⟨0,1⟩
def q : Bicyclic := ⟨1,0⟩

theorem pq : p * q = 1 := rfl

theorem unit {a b : Bicyclic} (t : a*b = 1) (u : b*a = 1) : a = 1 := by
  have h : a.i + (b.i - a.j) = 0 := congrArg i t
  have l : a.j + (b.j - a.i) = 0 := congrArg j u
  ext <;> simp only [one_i,one_j] <;> omega

abbrev Parity := Multiplicative (ZMod 2)

def odd : Parity := Multiplicative.ofAdd 1

def degree : Bicyclic →* Parity where
  toFun a := Multiplicative.ofAdd ((a.j : ZMod 2) - a.i)
  map_one' := by change Multiplicative.ofAdd ((0 : ℕ) - (0 : ℕ) : ZMod 2) = 1; simp
  map_mul' a b := by
    have h : ((a*b).j : ℤ) - (a*b).i = (a.j - (a.i : ℤ)) + (b.j - (b.i : ℤ)) := by
      change ((↑(b.j + (a.j - b.i)) : ℤ) - ↑(a.i + (b.i - a.j))) = _
      omega
    exact congrArg Multiplicative.ofAdd (show (((a*b).j : ZMod 2) - (a*b).i) =
      (a.j - (a.i : ZMod 2)) + (b.j - (b.i : ZMod 2)) by
        simpa using congrArg (fun n : ℤ => (n : ZMod 2)) h)

theorem factor (g : Parity) :
    ∃ a b : Bicyclic, degree a = g ∧ degree b = g⁻¹ ∧ a*b = 1 := by
  have h : g = 1 ∨ g = odd := by
    have : ∀ x : ZMod 2, x = 0 ∨ x = 1 := by decide
    exact (this g.toAdd).imp (congrArg Multiplicative.ofAdd) (congrArg Multiplicative.ofAdd)
  rcases h with rfl|rfl
  · exact ⟨1,1,map_one _,by simp,one_mul _⟩
  · exact ⟨p,q,by decide,by decide,pq⟩

end Bicyclic
end CatLib
