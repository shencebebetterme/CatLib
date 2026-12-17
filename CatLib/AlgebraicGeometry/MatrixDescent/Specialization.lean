/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-12 19:16:24 +08:00
-/
module

public import CatLib.AlgebraicGeometry.MatrixDescent.Basic

/-! # Specializing matrix identities

The same argument handles a rational point of a coordinate algebra
and a specialization of a finite set of field elements. In the
latter case the indexing set is a singleton.
-/

@[expose] public section
noncomputable section
namespace CatLib.Affine.MatrixDescent

open Matrix
open scoped Kronecker
set_option backward.isDefEq.respectTransparency false
variable {ι : Type*} {d : ι → ℕ} {K L : Type*} [Field K] [Field L]

/-- A ring homomorphism defined on a subring of families of scalars. -/
structure Specialization (I L K : Type*) [Field L] [Field K] where
  domain : Subring (I → L)
  value : domain →+* K

namespace Specialization

variable {I : Type*} (p : Specialization I L K)

/-- A function defined at the specialization, together with its value. -/
def Evaluates (f : I → L) (a : K) : Prop := ∃ h : f ∈ p.domain, p.value ⟨f,h⟩ = a

theorem unique {f : I → L} {a b : K} (ha : p.Evaluates f a) (hb : p.Evaluates f b) :
    a = b := by
  obtain ⟨_,ha⟩ := ha
  obtain ⟨_,hb⟩ := hb
  exact ha.symm.trans hb

theorem zero : p.Evaluates (fun _ => 0) 0 := ⟨p.domain.zero_mem,map_zero p.value⟩

theorem one : p.Evaluates (fun _ => 1) 1 := ⟨p.domain.one_mem,map_one p.value⟩

theorem mul {x y : I → L} {a b : K} (hx : p.Evaluates x a) (hy : p.Evaluates y b) :
    p.Evaluates (fun i => x i * y i) (a*b) := by
  obtain ⟨hx,rfl⟩ := hx
  obtain ⟨hy,rfl⟩ := hy
  exact ⟨p.domain.mul_mem hx hy,map_mul p.value ⟨x,hx⟩ ⟨y,hy⟩⟩

theorem sum {J : Type*} [Fintype J] {x : J → I → L} {a : J → K}
    (h : ∀ j, p.Evaluates (x j) (a j)) :
    p.Evaluates (fun i => ∑ j, x j i) (∑ j, a j) := by
  choose hx hv using h
  let t : J → p.domain := fun j => ⟨x j,hx j⟩
  have e : (fun i => ∑ j, x j i) = (∑ j, t j : p.domain).val := by
    ext i
    simp [t]
  rw [e]
  exact ⟨(∑ j, t j).property,(map_sum p.value t Finset.univ).trans
    (Finset.sum_congr rfl fun j _ => hv j)⟩

variable {m n r : Type*}

/-- Entrywise evaluation of a rectangular matrix. -/
def MatrixEval (x : I → Matrix m n L) (a : Matrix m n K) :=
  ∀ i j, p.Evaluates (fun t => x t i j) (a i j)

theorem matrix_eq {x y : I → Matrix m n L} {a b : Matrix m n K}
    (hx : p.MatrixEval x a) (hy : p.MatrixEval y b) (h : ∀ t, x t = y t) : a = b := by
  rw [funext h] at hx
  exact Matrix.ext fun i j => p.unique (hx i j) (hy i j)

theorem matrix_one [DecidableEq m] :
    p.MatrixEval (fun _ => (1 : Matrix m m L)) 1 := by
  intro i j
  by_cases e : i = j
  · subst j
    simpa using p.one
  · simpa [e,Matrix.one_apply] using p.zero

theorem matrix_mul [Fintype n] {x : I → Matrix m n L} {y : I → Matrix n r L}
    {a : Matrix m n K} {b : Matrix n r K} (hx : p.MatrixEval x a) (hy : p.MatrixEval y b) :
    p.MatrixEval (fun t => x t * y t) (a*b) := by
  intro i j
  exact p.sum (x := fun k t => x t i k * y t k j) (a := fun k => a i k * b k j)
    fun k => p.mul (hx i k) (hy k j)

theorem exists_matrix (x : I → Matrix m n L)
    (h : ∀ i j, (fun t => x t i j) ∈ p.domain) :
    ∃ a, p.MatrixEval x a :=
  ⟨Matrix.of fun i j => p.value ⟨_,h i j⟩,fun i j => ⟨h i j,rfl⟩⟩

theorem exists_invertible [Fintype n] [DecidableEq n] (g : I → GL n L)
    (h : ∀ i j, (fun t => g t i j) ∈ p.domain)
    (u : ∀ i j, (fun t => (g t)⁻¹ i j) ∈ p.domain) :
    ∃ a : GL n K, p.MatrixEval (fun t => (g t).val) a.val := by
  obtain ⟨v,hv⟩ := p.exists_matrix (fun t => (g t).val) h
  obtain ⟨w,hw⟩ := p.exists_matrix (fun t => ((g t)⁻¹).val) u
  exact ⟨⟨v,w,p.matrix_eq (p.matrix_mul hv hw) p.matrix_one fun t => (g t).val_inv,
    p.matrix_eq (p.matrix_mul hw hv) p.matrix_one fun t => (g t).inv_val⟩,hv⟩

end Specialization

end CatLib.Affine.MatrixDescent
