/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-12 20:01:12 +08:00
-/
module

public import CatLib.Models.VerlindeTwo.TensorOperators
public import CatLib.Models.VerlindeTwo.DividedIntertwining
public import Mathlib.Algebra.BigOperators.NatAntidiagonal

/-! # Tensoring intertwiners of the integral divided-power action

These are the matrix data used for arbitrary tensor words. No presentation
of the integral form is needed to check an intertwiner. It must intertwine
the ordinary generators and all divided powers and preserve integer weights.
-/

@[expose] public section
noncomputable section
namespace CatLib.VerlindeTwo
open Matrix QuantumSL2Generator
open scoped Kronecker
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 650000

/-- Matrices for the four generators, all divided powers and the grading.
This records operator data, without asserting relations on arbitrary inputs. -/
structure DividedOperators (k I : Type) where
  ops : Operators k I
  t : RootOperator → ℕ → Matrix I I k
  wt : I → ℤ

variable {k : Type} [Field k] {I J M N : Type}
    [Fintype I] [Fintype J] [Fintype M] [Fintype N]

/-- The divided-power data on a single alcove module. -/
def dividedAction {q : k} (hq : IsPrimitiveRoot q 8) (a : Weight) :
    DividedOperators k (BasisIndex a) where
  ops := action q a
  t := dividedPower hq a
  wt := basisWeight a

/-- A morphism of divided-power modules, written as a matrix. -/
structure DividedIntertwines (A : DividedOperators k I) (B : DividedOperators k J)
    (m : Matrix I J k) : Prop where
  basic : Intertwines A.ops B.ops m
  powers : ∀ d n, A.t d n * m = m * B.t d n
  weights : ∀ i j, m i j ≠ 0 → A.wt i = B.wt j

variable [DecidableEq I] [DecidableEq J] [DecidableEq M] [DecidableEq N]

namespace DividedOperators

/-- Term indexed by orders r on the first factor and s on the second.
The order of the operators in the lowering formula matters. -/
def term (u : kˣ) (A : DividedOperators k I) (B : DividedOperators k J)
    (d : RootOperator) (r s : ℕ) : Matrix (I × J) (I × J) k :=
  QuantumGroup.weight u (-(r : ℤ) * s) •
    match d with
    | .raise => A.t .raise r ⊗ₖ (B.ops K ^ r * B.t .raise s)
    | .lower => (A.ops Kinv ^ s * A.t .lower r) ⊗ₖ B.t .lower s

/-- Coproduct on the full family of operators. -/
def tensor (u : kˣ) (A : DividedOperators k I) (B : DividedOperators k J) :
    DividedOperators k (I × J) where
  ops := VerlindeTwo.tensor A.ops B.ops
  t d n := ∑ p ∈ Finset.antidiagonal n, term u A B d p.1 p.2
  wt i := A.wt i.1 + B.wt i.2

theorem tensor_t (u : kˣ) (A : DividedOperators k I) (B : DividedOperators k J)
    (d : RootOperator) (n : ℕ) :
    (tensor u A B).t d n = ∑ p ∈ Finset.antidiagonal n, term u A B d p.1 p.2 := rfl

end DividedOperators

namespace DividedIntertwines

variable {A : DividedOperators k I} {B : DividedOperators k J}
    {C : DividedOperators k M} {D : DividedOperators k N}
    {m : Matrix I J k} {n : Matrix M N k}

theorem id (A : DividedOperators k I) : DividedIntertwines A A 1 where
  basic := Intertwines.id _
  powers _ _ := by simp
  weights i j h := by
    by_cases e : i = j
    · rw [e]
    · simp [e] at h

omit [DecidableEq I] [DecidableEq J] [DecidableEq M] in
theorem comp {p : Matrix J M k} (h : DividedIntertwines A B m) (l : DividedIntertwines B C p) :
    DividedIntertwines A C (m * p) where
  basic := h.basic.comp l.basic
  powers d r := by
    rw [← Matrix.mul_assoc,h.powers,Matrix.mul_assoc,l.powers,Matrix.mul_assoc]
  weights i j hij := by
    by_contra ne
    apply hij
    rw [Matrix.mul_apply]
    apply Finset.sum_eq_zero
    intro x _
    by_contra hx
    obtain ⟨hm,hp⟩ := mul_ne_zero_iff.mp hx
    exact ne ((h.weights i x hm).trans (l.weights x j hp))

private theorem cartan_pow (h : DividedIntertwines A B m) (g : QuantumSL2Generator) (r : ℕ) :
    A.ops g ^ r * m = m * B.ops g ^ r := by
  induction r with
  | zero => simp
  | succ r ih =>
    rw [pow_succ,pow_succ,Matrix.mul_assoc,h.basic,← Matrix.mul_assoc,ih,Matrix.mul_assoc]

theorem product (h : DividedIntertwines A B m) (l : DividedIntertwines C D n) (u : kˣ) :
    DividedIntertwines (DividedOperators.tensor u A C) (DividedOperators.tensor u B D)
      (m ⊗ₖ n) where
  basic := h.basic.product l.basic
  powers d r := by
    rw [DividedOperators.tensor_t,DividedOperators.tensor_t,Matrix.sum_mul,Matrix.mul_sum]
    apply Finset.sum_congr rfl
    rintro ⟨x,y⟩ _
    cases d <;> simp only [DividedOperators.term,Matrix.smul_mul,Matrix.mul_smul,
      ← mul_kronecker_mul,Matrix.mul_assoc,h.powers,l.powers]
    · rw [← Matrix.mul_assoc _ n,l.cartan_pow,Matrix.mul_assoc]
    · rw [← Matrix.mul_assoc _ m,h.cartan_pow,Matrix.mul_assoc]
  weights i j hij := by
    obtain ⟨hm,hn⟩ := mul_ne_zero_iff.mp hij
    exact congrArg₂ (· + ·) (h.weights _ _ hm) (l.weights _ _ hn)

end DividedIntertwines
end CatLib.VerlindeTwo
