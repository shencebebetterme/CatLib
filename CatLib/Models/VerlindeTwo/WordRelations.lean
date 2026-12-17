/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-12 20:21:22 +08:00
-/
module

public import CatLib.Models.VerlindeTwo.TraceCategory

/-! # The quantum sl₂ relations on arbitrary summands

The coproduct gives the relations on all tensor words. For a retract of
a direct sum, test the relations on the jointly epimorphic components of
the retraction. In particular every operator system used in the trace
quotient carries a representation of the presented Drinfeld–Jimbo algebra.
-/

@[expose] public section
noncomputable section
namespace CatLib.VerlindeTwo
open QuantumSL2Generator Matrix TensorProduct
open scoped TensorProduct Kronecker
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000

variable {k I J : Type} [Field k] [Fintype I] [Fintype J]
    [DecidableEq I] [DecidableEq J]

/-- Kronecker product as an algebra homomorphism from the tensor product
of two matrix algebras. -/
def kroneckerAlgHom (k I J : Type) [Field k] [Fintype I] [Fintype J]
    [DecidableEq I] [DecidableEq J] :
    Matrix I I k ⊗[k] Matrix J J k →ₐ[k] Matrix (I × J) (I × J) k := by
  let l := TensorProduct.lift (Matrix.kroneckerBilinear (R := k)
    (α := k) (l := I) (m := I) (n := J) (p := J))
  have e (x : Matrix I I k) (y : Matrix J J k) : l (x ⊗ₜ[k] y) = x ⊗ₖ y := rfl
  refine AlgHom.ofLinearMap l ?_ ?_
  · rw [Algebra.TensorProduct.one_def,e,one_kronecker_one]
  · intro x y
    induction x using TensorProduct.inductionOn with
    | add x z i j => rw [add_mul,map_add,map_add,add_mul,i,j]
    | tmul x z =>
      induction y using TensorProduct.inductionOn with
      | add y w i j => rw [mul_add,map_add,map_add,mul_add,i,j]
      | tmul y w =>
        rw [Algebra.TensorProduct.tmul_mul_tmul,e,e,e,mul_kronecker_mul]

theorem tensor_relations {u : kˣ} {A : Operators k I} {B : Operators k J}
    (ha : QuantumSL2.Relations u A) (hb : QuantumSL2.Relations u B) :
    QuantumSL2.Relations u (tensor A B) := by
  let f := (kroneckerAlgHom k I J).comp (Algebra.TensorProduct.map
    (QuantumSL2.lift u A ha) (QuantumSL2.lift u B hb))
  have e (x y : QuantumSL2 u) :
      f (x ⊗ₜ[k] y) = QuantumSL2.lift u A ha x ⊗ₖ QuantumSL2.lift u B hb y := rfl
  have hg (g : QuantumSL2Generator) : f (QuantumSL2.delta u g) = tensor A B g := by
    cases g <;> simp only [QuantumSL2.delta,tensor,map_add,e,map_one,QuantumSL2.lift_gen]
  have h := QuantumSL2.delta_relations u
  constructor
  · simpa only [map_mul,map_one,hg] using congrArg f h.inv_right
  · simpa only [map_mul,map_one,hg] using congrArg f h.inv_left
  · simpa only [map_mul,map_smul,hg] using congrArg f h.conjugate_E
  · simpa only [map_mul,map_smul,hg] using congrArg f h.conjugate_F
  · simpa only [map_mul,map_sub,map_smul,hg] using congrArg f h.commutator

variable {q : k} {hq : IsPrimitiveRoot q 8} {A : DividedOperators k I}

theorem Envelope.jointly_epi (D : Envelope hq A) {x y : Matrix I I k}
    (h : ∀ s, x * D.i s = y * D.i s) : x = y := by
  let := D.finite
  let := D.finiteJ
  calc
    x = x * ∑ s, D.i s * D.p s := by rw [D.total,Matrix.mul_one]
    _ = y * ∑ s, D.i s * D.p s := by
      rw [Matrix.mul_sum,Matrix.mul_sum]
      exact Finset.sum_congr rfl fun s _ => by rw [← Matrix.mul_assoc,h,Matrix.mul_assoc]
    _ = y := by rw [D.total,Matrix.mul_one]

variable [CharZero k]

theorem Word.relations (w : Word hq A) : QuantumSL2.Relations (parameter hq) A.ops := by
  induction w with
  | single a => exact VerlindeTwo.relations hq a
  | append _ b ih => exact tensor_relations ih (VerlindeTwo.relations hq b)

theorem Envelope.relations (D : Envelope hq A) : QuantumSL2.Relations (parameter hq) A.ops := by
  let := D.finiteJ
  let := D.eqJ
  have h (s : D.S) := (D.word s).relations
  have e (s : D.S) (g : QuantumSL2Generator) :
      A.ops g * D.i s = D.i s * (D.moduleAt s).ops g := (D.incl s).basic g
  have e₂ (s : D.S) (g l : QuantumSL2Generator) :
      A.ops g * A.ops l * D.i s = D.i s * ((D.moduleAt s).ops g * (D.moduleAt s).ops l) := by
    rw [Matrix.mul_assoc,e,← Matrix.mul_assoc,e,Matrix.mul_assoc]
  have e₃ (s : D.S) (g : QuantumSL2Generator) :
      A.ops K * A.ops g * A.ops Kinv * D.i s =
        D.i s * ((D.moduleAt s).ops K * (D.moduleAt s).ops g * (D.moduleAt s).ops Kinv) := by
    rw [Matrix.mul_assoc,e,← Matrix.mul_assoc,e₂,Matrix.mul_assoc]
  constructor <;> apply D.jointly_epi <;> intro s
  · rw [e₂,(h s).inv_right,Matrix.mul_one,Matrix.one_mul]
  · rw [e₂,(h s).inv_left,Matrix.mul_one,Matrix.one_mul]
  · rw [e₃,(h s).conjugate_E,Matrix.smul_mul,e,Matrix.mul_smul]
  · rw [e₃,(h s).conjugate_F,Matrix.smul_mul,e,Matrix.mul_smul]
  · rw [Matrix.sub_mul,e₂,e₂,← Matrix.mul_sub,(h s).commutator,
      Matrix.mul_smul,Matrix.mul_sub,Matrix.smul_mul,Matrix.sub_mul,e,e]

/-- The ordinary quantum group representation on each tensor-generated summand. -/
def Summand.representation (X : Summand hq) :
    QuantumSL2 (parameter hq) →ₐ[k] Matrix X.I X.I k :=
  QuantumSL2.lift _ _ X.presentation.relations

@[simp] theorem Summand.representation_gen (X : Summand hq) (g : QuantumSL2Generator) :
    X.representation (QuantumSL2.gen (parameter hq) g) = X.act.ops g :=
  QuantumSL2.lift_gen _ _ _ _

end CatLib.VerlindeTwo
