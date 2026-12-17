/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-12 19:15:33 +08:00
-/
module

public import Mathlib.LinearAlgebra.Matrix.Kronecker
public import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs

/-! # Diagrams of matrices for tensor functors

Each variable is one finite dimensional space. A map may have the
ground field, one variable, or two tensored variables at either end.
This includes ordinary arrows, tensor constraints, parity, and the
unit. A comparison intertwines all these maps at once.
-/

@[expose] public section
noncomputable section
namespace CatLib.Affine.MatrixDescent

open Matrix
open scoped Kronecker
set_option backward.isDefEq.respectTransparency false
variable {ι : Type*} {d : ι → ℕ} {K L : Type*} [Field K] [Field L]

/-- Bases are allowed to vary independently at the different objects. -/
abbrev Frames (d : ι → ℕ) (K : Type*) [Field K] := ∀ i, GL (Fin (d i)) K

/-- Domains and codomains occurring in the structure maps. -/
inductive Slot (ι : Type*)
  | unit
  | single (i : ι)
  | pair (i j : ι)

namespace Slot

/-- Index set of a product basis. -/
def index (d : ι → ℕ) : Slot ι → Type
  | unit => Unit
  | single i => Fin (d i)
  | pair i j => Fin (d i) × Fin (d j)

instance (s : Slot ι) : Fintype (index d s) := by cases s <;> simp only [index] <;> infer_instance
instance (s : Slot ι) : DecidableEq (index d s) := by cases s <;> simp only [index] <;> infer_instance

/-- The matrix acting on the indicated slot. -/
def matrix (g : Frames d K) : (s : Slot ι) → Matrix (index d s) (index d s) K
  | unit => 1
  | single i => (g i).val
  | pair i j => (g i).val ⊗ₖ (g j).val

@[simp] theorem matrix_one (s : Slot ι) : matrix (1 : Frames d K) s = 1 := by
  cases s with
  | unit => rfl
  | single i => rfl
  | pair i j => exact one_kronecker_one

@[simp] theorem matrix_mul (g h : Frames d K) (s : Slot ι) :
    matrix (g * h) s = matrix g s * matrix h s := by
  cases s with
  | unit => exact (Matrix.one_mul _).symm
  | single i => rfl
  | pair i j => exact Matrix.mul_kronecker_mul _ _ _ _

@[simp] theorem matrix_inv_mul (g : Frames d K) (s : Slot ι) :
    matrix g⁻¹ s * matrix g s = 1 := by
  rw [← matrix_mul,inv_mul_cancel,matrix_one]

/-- The finite set of variables that affect the matrix. -/
def support [DecidableEq ι] : Slot ι → Finset ι
  | unit => ∅
  | single i => {i}
  | pair i j => {i,j}

end Slot

/-- A single map in a diagram of finite dimensional vector spaces. -/
structure Arrow (d : ι → ℕ) (K : Type*) where
  dom : Slot ι
  cod : Slot ι
  mat : Matrix (Slot.index d cod) (Slot.index d dom) K

namespace Arrow

def support [DecidableEq ι] (a : Arrow d K) := a.dom.support ∪ a.cod.support

/-- The matrix of this arrow in a new system of bases. -/
def change (a : Arrow d K) (g : Frames d K) :=
  a.cod.matrix g * a.mat * a.dom.matrix g⁻¹

/-- Intertwining after extension along the two field embeddings. -/
def Intertwines (a : Arrow d K) (σ τ : K →+* L) (g : Frames d L) :=
  a.cod.matrix g * a.mat.map σ = a.mat.map τ * a.dom.matrix g

theorem Intertwines.triple {a : Arrow d K} {σ τ : K →+* L} {g h l : Frames d L}
    (hg : a.Intertwines σ τ g) (hh : a.Intertwines σ τ h) (hl : a.Intertwines σ τ l) :
    a.Intertwines σ τ (g * h⁻¹ * l) := by
  unfold Intertwines at *
  have e : a.cod.matrix h⁻¹ * a.mat.map τ = a.mat.map σ * a.dom.matrix h⁻¹ := by
    calc
      _ = a.cod.matrix h⁻¹ * (a.mat.map τ * a.dom.matrix h) * a.dom.matrix h⁻¹ := by
        rw [Matrix.mul_assoc, Matrix.mul_assoc, ← Slot.matrix_mul, mul_inv_cancel,
          Slot.matrix_one,Matrix.mul_one]
      _ = _ := by rw [← hh,← Matrix.mul_assoc, Slot.matrix_inv_mul, Matrix.one_mul]
  simp only [Slot.matrix_mul,Matrix.mul_assoc]
  rw [hl,← Matrix.mul_assoc (a.cod.matrix h⁻¹),e,Matrix.mul_assoc,
    ← Matrix.mul_assoc (a.cod.matrix g),hg,Matrix.mul_assoc]

end Arrow

end CatLib.Affine.MatrixDescent
