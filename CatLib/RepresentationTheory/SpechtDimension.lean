/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-12 16:10:43 +08:00
-/
module

public import CatLib.RepresentationTheory.RectangularSpecht
public import CatLib.RepresentationTheory.TableauDiagonals
public import Mathlib.LinearAlgebra.Dimension.Finite

/-! # A factorial lower bound for square Specht modules

Pair translates of a square Young symmetrizer with the inverse translates.
The resulting matrix of products is diagonal, by the collision lemma.
Consequently the translates are independent even after mapping to any
algebra in which the symmetrizer survives.
-/

@[expose] public section
noncomputable section
namespace CatLib.RectangularTableau
open Equiv
open scoped MonoidAlgebra
variable {k : Type*} [Field k] [CharZero k] {m : ℕ}

local notation "G" => Perm (Box (2*m) (2*m))
local notation "j" => MonoidAlgebra.of k (G)
local notation "e" => young k (2*m) (2*m)

theorem diagonal_orthogonal {p q : Fin m → Perm (Fin m)} (hne : p ≠ q) :
    ((e) * (j) (diagonalPerm p)⁻¹) * ((j) (diagonalPerm q) * (e)) = 0 := by
  have nontriv : (diagonalPerm p)⁻¹ * diagonalPerm q ≠ 1 :=
    fun h => hne (diagonalPerm_injective (inv_mul_eq_one.mp h))
  have collision := diagonal_collision ((preserving diagonal).mul_mem
    ((preserving diagonal).inv_mem (diagonalPerm_mem p)) (diagonalPerm_mem q)) nontriv
  rw [← mul_assoc, mul_assoc (e), ← map_mul, young, mul_assoc (columnSum _ _ _) (rowSum _ _ _),
    mul_assoc (columnSum _ _ _), ← mul_assoc _ (columnSum _ _ _),
    collision_vanish k _ _ _ collision, zero_mul, mul_zero]

variable {B : Type*} [Ring B] [Algebra k B] (a : k[Perm (Box (2*m) (2*m))] →ₐ[k] B)

/-- The independent translates remain independent in every quotient on
which the square Specht module acts nontrivially. -/
theorem independent (h : a (e) ≠ 0) :
    LinearIndependent k (fun p : Fin m → Perm (Fin m) => a ((j) (diagonalPerm p) * (e))) := by
  classical
  obtain ⟨c,hc⟩ := normalize k (2*m) (2*m)
  have square : a ((e) * (e)) ≠ 0 := by
    intro hz
    apply h
    rw [← hc, map_smul, hz, smul_zero]
  apply Fintype.linearIndependent_iff.mpr
  intro g hg p
  have hp := congrArg (a ((e) * (j) (diagonalPerm p)⁻¹) * ·) hg
  rw [mul_zero, Finset.mul_sum, Finset.sum_eq_single p] at hp
  · have self : ((e) * (j) (diagonalPerm p)⁻¹) * ((j) (diagonalPerm p) * (e)) = (e) * (e) := by
      rw [← mul_assoc, mul_assoc (e), ← map_mul, inv_mul_cancel, map_one, mul_one]
    rw [mul_smul_comm, ← map_mul a, self] at hp
    exact (smul_eq_zero.mp hp).resolve_right square
  · intro q _ hn
    rw [mul_smul_comm, ← map_mul a, diagonal_orthogonal hn.symm, map_zero, smul_zero]
  · simp

/-- A lower bound sufficient to detect superexponential growth. -/
theorem factorial_le_finrank [Module.Finite k B] (h : a (e) ≠ 0) :
    m.factorial ^ m ≤ Module.finrank k B := by
  simpa only [Fintype.card_fun, Fintype.card_perm, Fintype.card_fin] using
    (independent a h).fintype_card_le_finrank

end CatLib.RectangularTableau
