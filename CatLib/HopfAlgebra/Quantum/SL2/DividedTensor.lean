/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-12 20:01:12 +08:00
-/
module

public import CatLib.HopfAlgebra.Quantum.SL2.TensorOperators
public import CatLib.HopfAlgebra.Quantum.DividedPowerPlane
public import Mathlib.Algebra.BigOperators.NatAntidiagonal

/-! # Tensoring intertwiners of the integral divided-power action

These are the matrix data used for arbitrary tensor words. No presentation
of the integral form is needed to check an intertwiner. It must intertwine
the ordinary generators and all divided powers and preserve integer weights.
-/

@[expose] public section
noncomputable section
namespace CatLib.QuantumSL2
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
  ops := QuantumSL2.tensor A.ops B.ops
  t d n := ∑ p ∈ Finset.antidiagonal n, term u A B d p.1 p.2
  wt i := A.wt i.1 + B.wt i.2

theorem tensor_t (u : kˣ) (A : DividedOperators k I) (B : DividedOperators k J)
    (d : RootOperator) (n : ℕ) :
    (tensor u A B).t d n = ∑ p ∈ Finset.antidiagonal n, term u A B d p.1 p.2 := rfl

end DividedOperators

/-- An intertwiner commutes with every ordinary power. -/
theorem power_intertwines
    {A : Matrix I I k} {B : Matrix J J k} {T : Matrix I J k}
    (h : A * T = T * B) (n : ℕ) : A ^ n * T = T * B ^ n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ,pow_succ,Matrix.mul_assoc,h,← Matrix.mul_assoc,ih,Matrix.mul_assoc]

open QuantumGroup in
/-- Intertwining a generator implies intertwining its normalized powers. -/
theorem normalizedPower_intertwines (u : kˣ)
    {I J : Type} [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J]
    {A : Matrix I I k} {B : Matrix J J k} {T : Matrix I J k}
    (h : A * T = T * B) (n : ℕ) :
    normalizedPower u A n * T = T * normalizedPower u B n := by
  rw [normalizedPower,normalizedPower,Matrix.smul_mul,Matrix.mul_smul,power_intertwines h]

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
    A.ops g ^ r * m = m * B.ops g ^ r :=
  power_intertwines (h.basic g) r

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
/-- The trivial module. It is also the empty tensor product. -/
def trivial (k : Type) [Field k] : DividedOperators k (Fin 1) where
  ops
    | E | F => 0
    | K | Kinv => 1
  t _ n := if n = 0 then 1 else 0
  wt _ := 0

/-- The two-dimensional fundamental module in decreasing weight order. -/
def standardAction (u : kˣ) : Operators k (Fin 2)
  | E => Matrix.single 0 1 1
  | F => Matrix.single 1 0 1
  | K => Matrix.diagonal fun i => if i = 0 then u.val else u.val⁻¹
  | Kinv => Matrix.diagonal fun i => if i = 0 then u.val⁻¹ else u.val

/-- The divided powers of order at least two on the fundamental module vanish. -/
def std (u : kˣ) : DividedOperators k (Fin 2) where
  ops := standardAction u
  t d n := match n with
    | 0 => 1
    | 1 => standardAction u d.gen
    | _ + 2 => 0
  wt i := if i = 0 then 1 else -1

end CatLib.QuantumSL2
