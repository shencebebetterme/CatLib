/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-31 20:20:35 +08:00
-/
module

public import Mathlib.Analysis.Analytic.Constructions
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Tactic.LinearCombination

/-! # A rational line with pairwise distinct collision parameters -/

@[expose] public section
noncomputable section
namespace CatLib.Frobenius.Pencil
open Filter Function Set Topology
open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 680000

variable {n : ℕ}


abbrev Points (n : ℕ) := Fin n → ℂ
abbrev Pair (n : ℕ) := {u : Fin n × Fin n // u.1 < u.2}

def speed (i : Fin n) : ℂ := 2 ^ i.val
def start (n : ℕ) : Points n := fun i => (speed i)^2
def travel (z : Points n) (t : ℂ) : Points n := fun i => z i + speed i * t
def collision (z : Points n) (u : Pair n) :=
  (z u.val.2 - z u.val.1) / (speed u.val.1 - speed u.val.2)

theorem speed_injective (n : ℕ) : Injective (@speed n) := by
  intro i j h
  have e : (2:ℕ) ^ i.val = 2 ^ j.val := by exact_mod_cast (show (2:ℂ)^i.val = 2^j.val from h)
  exact Fin.ext ((show StrictMono (fun j : ℕ => (2:ℕ)^j) from fun _ _ => Nat.pow_lt_pow_right (by decide)).injective e)

theorem collision_iff (z : Points n) (t : ℂ) (u : Pair n) :
    collision z u = t ↔ travel z t u.val.1 = travel z t u.val.2 := by
  have nz := sub_ne_zero.mpr ((speed_injective n).ne u.property.ne)
  rw [collision,div_eq_iff nz,travel,travel]
  constructor <;> intro h <;> linear_combination -h

theorem misses (z : Points n) (t : ℂ) :
    t ∉ range (collision z) ↔ Injective (travel z t) := by
  constructor
  · intro h i j e
    rcases lt_trichotomy i j with a|a|a
    · exact (h ⟨⟨(i,j),a⟩,(collision_iff _ _ _).mpr e⟩).elim
    · exact a
    exact (h ⟨⟨(j,i),a⟩,(collision_iff _ _ _).mpr e.symm⟩).elim
  rintro f ⟨u,h⟩
  exact u.property.ne (f ((collision_iff _ _ _).mp h))

theorem collision_start (u : Pair n) :
    collision (start n) u = -(speed u.val.1 + speed u.val.2) := by
  rw [collision_iff]
  unfold travel start
  ring

private theorem separate {i j u v : ℕ} (a : i < j) (b : u < v) (e : (2:ℕ)^i + 2^j = 2^u + 2^v) :
    i = u ∧ j = v := by
  have r {x y z : ℕ} (h : x < y) (k : y < z) : 2^x + 2^y < (2:ℕ)^z := by
    have l := Nat.pow_lt_pow_right (show 1 < (2:ℕ) from by decide) h
    have t := Nat.pow_le_pow_right (show 0 < (2:ℕ) from by decide) k
    rw [pow_succ] at t
    omega
  rcases lt_trichotomy j v with h|h|h
  · exact ((lt_of_lt_of_le (r a h) (Nat.le_add_left _ _)).ne e).elim
  · subst v
    exact ⟨(show StrictMono (fun j : ℕ => (2:ℕ)^j) from fun _ _ => Nat.pow_lt_pow_right (by decide)).injective (Nat.add_right_cancel e),rfl⟩
  exact ((lt_of_lt_of_le (r b h) (Nat.le_add_left _ _)).ne e.symm).elim

theorem distinct (n : ℕ) : Injective (collision (start n)) := by
  rintro ⟨⟨i,j⟩,a⟩ ⟨⟨u,v⟩,b⟩ h
  rw [collision_start,collision_start,neg_inj] at h
  change (2:ℂ)^i.val + 2^j.val = 2^u.val + 2^v.val at h
  obtain ⟨p,q⟩ := separate (show i.val < j.val from a) (show u.val < v.val from b)
    (by exact_mod_cast h)
  exact Subtype.ext (Prod.ext (Fin.ext p) (Fin.ext q))

def value (u : Pair n) : ℚ := -(2 ^ u.val.1.val + 2 ^ u.val.2.val)

theorem rational (u : Pair n) :
    (value u : ℂ) = collision (start n) u := by
  rw [collision_start,value,speed,speed]
  push_cast
  rfl

end CatLib.Frobenius.Pencil
