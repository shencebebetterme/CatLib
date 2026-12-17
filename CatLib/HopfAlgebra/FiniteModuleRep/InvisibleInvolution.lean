/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-12 14:25:27 +08:00
-/
module

public import Mathlib.GroupTheory.Subgroup.Centralizer
public import Mathlib.LinearAlgebra.Dimension.Finite
public import Mathlib.LinearAlgebra.FiniteDimensional.Basic

/-! # A central involution invisible to all finite-dimensional representations

Use the centralizer of the bit flip on a binary sequence with an extra bit.
Flipping coordinate i and adding coordinate j to the extra bit commute for
i ≠ j. For i = j their commutator is the central involution z. If a
representation detected z, the images of the coordinate flips would be
linearly independent by taking commutators. This works over every field.
-/

@[expose] public section
namespace CatLib.InvisibleInvolution

abbrev State := (ℕ → Bool) × Bool

/-- Flip the last bit. -/
def flip : Equiv.Perm State where
  toFun p := (p.1, !p.2)
  invFun p := (p.1, !p.2)
  left_inv p := by simp
  right_inv p := by simp

/-- The group of all permutations commuting with the last-bit flip. -/
abbrev G := ↥(Subgroup.centralizer ({flip} : Set (Equiv.Perm State)))

def z : G := ⟨flip, Subgroup.mem_centralizer_singleton_iff.mpr rfl⟩

theorem central (x : G) : z * x = x * z :=
  Subtype.ext (Subgroup.mem_centralizer_singleton_iff.mp x.property).symm

theorem z_mul_z : z * z = 1 := by
  apply Subtype.ext
  apply Equiv.ext
  intro p
  change (p.1, !(!p.2)) = p
  simp

theorem z_ne_one : z ≠ 1 := by
  intro h
  have e := congrArg (fun a : G => (a.val (fun _ => false, false)).2) h
  change true = false at e
  contradiction

def toggle (i : ℕ) (p : State) : State :=
  (Function.update p.1 i (!p.1 i), p.2)

theorem toggle_twice (i : ℕ) (p : State) : toggle i (toggle i p) = p := by
  simp [toggle]

/-- Flip one coordinate of the sequence. -/
def x (i : ℕ) : G :=
  ⟨⟨toggle i, toggle i, toggle_twice i, toggle_twice i⟩,
    Subgroup.mem_centralizer_singleton_iff.mpr (Equiv.ext fun _ => rfl)⟩

def shear (i : ℕ) (p : State) : State := (p.1, if p.1 i then !p.2 else p.2)

theorem shear_twice (i : ℕ) (p : State) : shear i (shear i p) = p := by
  cases h : p.1 i <;> simp [shear, h]

/-- Add a coordinate to the extra bit. -/
def y (i : ℕ) : G :=
  ⟨⟨shear i, shear i, shear_twice i, shear_twice i⟩,
    Subgroup.mem_centralizer_singleton_iff.mpr (Equiv.ext fun p => by
      change shear i (flip p) = flip (shear i p)
      cases h : p.1 i <;> simp [shear, flip, h])⟩

theorem off_diagonal {i j : ℕ} (h : i ≠ j) : y i * x j = x j * y i := by
  apply Subtype.ext
  apply Equiv.ext
  intro p
  change shear i (toggle j p) = toggle j (shear i p)
  simp [shear, toggle, h]

theorem diagonal (i : ℕ) : y i * x i = z * (x i * y i) := by
  apply Subtype.ext
  apply Equiv.ext
  intro p
  change shear i (toggle i p) = flip (toggle i (shear i p))
  cases h : p.1 i <;> simp [shear, toggle, flip, h]

/-- Every homomorphism into a finite-dimensional algebra kills z. -/
theorem invisible (k : Type*) [Field k] {A : Type*} [Ring A] [Algebra k A]
    [FiniteDimensional k A] (ρ : G →* A) : ρ z = 1 := by
  by_contra h
  have hcomm (i : ℕ) : ρ (y i) * ρ (x i) - ρ (x i) * ρ (y i) ≠ 0 := by
    rw [← map_mul, diagonal, ← map_mul, map_mul]
    intro e
    apply h
    exact (Group.isUnit (x i * y i)).map ρ |>.mul_left_inj.mp
      ((sub_eq_zero.mp e).trans (one_mul _).symm)
  apply Module.Finite.not_linearIndependent_of_infinite (R := k) (fun i => ρ (x i))
  refine linearIndependent_iff'.mpr fun s c hc i hi => ?_
  have e := congrArg (fun a : A => ρ (y i) * a - a * ρ (y i)) hc
  simp only [Finset.mul_sum, Finset.sum_mul, mul_smul_comm, smul_mul_assoc,
    ← Finset.sum_sub_distrib, ← smul_sub, mul_zero, zero_mul, sub_zero] at e
  rw [Finset.sum_eq_single_of_mem i hi] at e
  · exact (smul_eq_zero.mp e).resolve_right (hcomm i)
  · intro j _ hj
    rw [← map_mul, ← map_mul, off_diagonal hj.symm, sub_self, smul_zero]

end CatLib.InvisibleInvolution
