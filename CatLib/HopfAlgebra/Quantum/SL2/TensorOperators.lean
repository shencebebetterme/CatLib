/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-12 19:49:59 +08:00
-/
module

public import CatLib.HopfAlgebra.Quantum.SL2.Coproduct
public import Mathlib.LinearAlgebra.Matrix.Kronecker

/-! # Associativity on tensor products of intertwiners -/

@[expose] public section
noncomputable section
namespace CatLib.QuantumSL2
open Matrix QuantumSL2Generator
open scoped Kronecker
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000

/-- The two choices of root operator for sl₂. -/
inductive RootOperator
  | raise
  | lower
  deriving DecidableEq

def RootOperator.gen : RootOperator → QuantumSL2Generator
  | .raise => E
  | .lower => F

variable {k : Type} [Field k] {I J M N : Type}
    [Fintype I] [Fintype J] [Fintype M] [Fintype N]
    [DecidableEq I] [DecidableEq J] [DecidableEq M] [DecidableEq N]

theorem kronecker_pow {m n : Type*} [Fintype m] [Fintype n] [DecidableEq m] [DecidableEq n]
    (A : Matrix m m k) (B : Matrix n n k) (r : ℕ) : (A ⊗ₖ B)^r = (A^r) ⊗ₖ (B^r) := by
  induction r with
  | zero => simp only [pow_zero,one_kronecker_one]
  | succ r ih => rw [pow_succ,ih,← mul_kronecker_mul,← pow_succ,← pow_succ]

abbrev Operators (k I : Type) := QuantumSL2Generator → Matrix I I k

/-- The four formulas for the coproduct on a general pair of actions. -/
def tensor (A : Operators k I) (B : Operators k J) : Operators k (I × J)
  | E => A E ⊗ₖ B K + (1 : Matrix I I k) ⊗ₖ B E
  | F => A F ⊗ₖ (1 : Matrix J J k) + A Kinv ⊗ₖ B F
  | K => A K ⊗ₖ B K
  | Kinv => A Kinv ⊗ₖ B Kinv

def Intertwines (A : Operators k I) (B : Operators k J) (m : Matrix I J k) :=
  ∀ g, A g * m = m * B g

namespace Intertwines

variable {A : Operators k I} {B : Operators k J} {C : Operators k M} {D : Operators k N}
    {m : Matrix I J k} {n : Matrix M N k}

theorem id (A : Operators k I) : Intertwines A A 1 := fun _ => by simp

omit [DecidableEq I] [DecidableEq J] [DecidableEq M] in
theorem comp {p : Matrix J M k} (h : Intertwines A B m) (l : Intertwines B C p) :
    Intertwines A C (m * p) := by
  intro g
  rw [← Matrix.mul_assoc,h g,Matrix.mul_assoc,l g,Matrix.mul_assoc]

theorem product (h : Intertwines A B m) (l : Intertwines C D n) :
    Intertwines (tensor A C) (tensor B D) (m ⊗ₖ n) := by
  intro g
  cases g <;> simp only [tensor,Matrix.add_mul,Matrix.mul_add,← mul_kronecker_mul,
    Matrix.one_mul,Matrix.mul_one,h _,l _]

omit [DecidableEq N] in
theorem associate {v : Matrix ((I × J) × M) N k} (h : Intertwines (tensor (tensor A B) C) D v) :
    Intertwines (tensor A (tensor B C)) D (v.submatrix (Equiv.prodAssoc I J M).symm _root_.id) := by
  let e := (Equiv.prodAssoc I J M).symm
  intro g
  have eq : tensor A (tensor B C) g = (tensor (tensor A B) C g).submatrix e e := by
    cases g <;> simp only [tensor,add_kronecker,kronecker_add,submatrix_add,Pi.add_apply,e,
      kronecker_assoc',
      ← Matrix.one_kronecker_one, add_assoc]
  rw [eq,submatrix_mul_equiv,h g,submatrix_mul _ _ e _root_.id _root_.id Function.bijective_id]
  rfl

end Intertwines

end CatLib.QuantumSL2
