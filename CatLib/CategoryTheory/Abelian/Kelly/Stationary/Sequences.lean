/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-25 16:19:03 +08:00
-/
module

public import Mathlib.RingTheory.TensorProduct.Maps
public import Mathlib.Algebra.Algebra.Pi
public import Mathlib.Data.Fintype.Order


/-! # Stationary sequences over a commutative algebra

For each N the points below N and the tail form a finite partition.
The corresponding orthogonal idempotents allow a sequence stationary
from N to be expressed as a finite sum with constant coefficients.
-/

@[expose] public section
noncomputable section
namespace CatLib.Kelly.Stationary
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 500000

universe u v w
open scoped TensorProduct
variable (k : Type u) [CommRing k] (R : Type v) [CommRing R] [Algebra k R]

def sequences : Subalgebra k (ℕ → R) where
  carrier := {f | ∃ N, ∀ i ≥ N, f i = f N}
  add_mem' := by
    rintro a b ⟨m,u⟩ ⟨n,v⟩
    refine ⟨max m n,fun i hi => ?_⟩
    exact congrArg₂ (· + ·)
      ((u i (le_trans (le_max_left _ _) hi)).trans (u _ (le_max_left _ _)).symm)
      ((v i (le_trans (le_max_right _ _) hi)).trans (v _ (le_max_right _ _)).symm)
  mul_mem' := by
    rintro a b ⟨m,u⟩ ⟨n,v⟩
    refine ⟨max m n,fun i hi => ?_⟩
    exact congrArg₂ (· * ·)
      ((u i (le_trans (le_max_left _ _) hi)).trans (u _ (le_max_left _ _)).symm)
      ((v i (le_trans (le_max_right _ _) hi)).trans (v _ (le_max_right _ _)).symm)
  zero_mem' := ⟨0,fun _ _ => rfl⟩
  one_mem' := ⟨0,fun _ _ => rfl⟩
  algebraMap_mem' _ := ⟨0,fun _ _ => rfl⟩

abbrev Seq := ↥(sequences k R)

def eval (i : ℕ) : Seq k R →ₐ[k] R where
  toFun a := a.val i
  map_add' _ _ := rfl
  map_mul' _ _ := rfl
  map_zero' := rfl
  map_one' := rfl
  commutes' _ := rfl

def const : R →ₐ[k] Seq k R where
  toFun a := ⟨fun _ => a,0,fun _ _ => rfl⟩
  map_add' _ _ := rfl
  map_mul' _ _ := rfl
  map_zero' := rfl
  map_one' := rfl
  commutes' _ := rfl

@[simp] theorem eval_const (i : ℕ) (a : R) : eval k R i (const k R a) = a := rfl

variable {k R}

theorem ext {a b : Seq k R} (h : ∀ i, eval k R i a = eval k R i b) : a = b :=
  Subtype.ext (funext h)

def Stable (a : Seq k R) (N : ℕ) : Prop := ∀ i ≥ N, eval k R i a = eval k R N a

theorem stable (a : Seq k R) : ∃ N, Stable a N := a.property

theorem Stable.mono {a : Seq k R} {m n : ℕ} (h : Stable a m) (l : m ≤ n) : Stable a n :=
  fun i hi => (h i (l.trans hi)).trans (h n l).symm

theorem uniform {ι : Type w} [Finite ι] (a : ι → Seq k R) : ∃ N, ∀ i, Stable (a i) N := by
  classical
  let := Fintype.ofFinite ι
  choose n hn using fun i => stable (a i)
  exact ⟨Finset.univ.sup n,fun i => (hn i).mono (Finset.le_sup (f := n) (Finset.mem_univ i))⟩

def index (N i : ℕ) : Fin (N + 1) := ⟨min i N,Nat.lt_succ_of_le (min_le_right _ _)⟩

theorem Stable.index_eq {a : Seq k R} {N : ℕ} (h : Stable a N) (i : ℕ) :
    eval k R (index N i) a = eval k R i a := by
  change eval k R (min i N) a = _
  rcases le_total i N with l|l
  · rw [min_eq_left l]
  · rw [min_eq_right l,h i l]

variable (k R)

def piece (N : ℕ) (j : Fin (N+1)) : Seq k R :=
  ⟨fun i => if j = index N i then 1 else 0,N,fun i hi => by
    dsimp only
    rw [show index N i = index N N from Fin.ext ((min_eq_right hi).trans (min_self _).symm)]⟩

theorem eval_piece (N i : ℕ) (j : Fin (N+1)) :
    eval k R i (piece k R N j) = if j = index N i then 1 else 0 := rfl

theorem expand {a : Seq k R} {N : ℕ} (h : Stable a N) :
    ∑ j : Fin (N+1), piece k R N j * const k R (eval k R j a) = a := by
  apply ext
  intro i
  simp only [map_sum,map_mul,eval_piece,eval_const,ite_mul,one_mul,zero_mul]
  rw [Finset.sum_ite_eq' _ (index N i),ite_eq_left (Finset.mem_univ _),h.index_eq]

end CatLib.Kelly.Stationary
