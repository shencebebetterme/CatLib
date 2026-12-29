/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Extracted from CatLib.HopfAlgebra.Quantum.SL2.WordRelations.
-/
module

public import CatLib.HopfAlgebra.Quantum.SL2.TensorOperators

/-! # Kronecker representations of the quantum sl₂ coproduct

The same algebra map computes the action of the coproduct on generators
and proves that the four resulting matrices satisfy the defining relations.
-/

@[expose] public section
noncomputable section
namespace CatLib.QuantumSL2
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

variable {u : kˣ} {A : Operators k I} {B : Operators k J}

/-- The algebra map on the two factors before composition with the coproduct. -/
def tensorMatrix (ha : Relations u A) (hb : Relations u B) :
    QuantumSL2 u ⊗[k] QuantumSL2 u →ₐ[k] Matrix (I × J) (I × J) k :=
  (kroneckerAlgHom k I J).comp (Algebra.TensorProduct.map
    (QuantumSL2.lift u A ha) (QuantumSL2.lift u B hb))

theorem tensorMatrix_delta (ha : Relations u A) (hb : Relations u B) (g : QuantumSL2Generator) :
    tensorMatrix ha hb (QuantumSL2.delta u g) = tensor A B g := by
  have e (x y : QuantumSL2 u) :
      tensorMatrix ha hb (x ⊗ₜ[k] y) = QuantumSL2.lift u A ha x ⊗ₖ QuantumSL2.lift u B hb y := rfl
  cases g <;> simp only [QuantumSL2.delta,tensor,map_add,e,map_one,QuantumSL2.lift_gen]

theorem tensor_relations (ha : Relations u A) (hb : Relations u B) :
    Relations u (tensor A B) := by
  let f := tensorMatrix ha hb
  have hg (g : QuantumSL2Generator) : f (QuantumSL2.delta u g) = tensor A B g :=
    tensorMatrix_delta ha hb g
  have h := QuantumSL2.delta_relations u
  constructor
  · simpa only [map_mul,map_one,hg] using congrArg f h.inv_right
  · simpa only [map_mul,map_one,hg] using congrArg f h.inv_left
  · simpa only [map_mul,map_smul,hg] using congrArg f h.conjugate_E
  · simpa only [map_mul,map_smul,hg] using congrArg f h.conjugate_F
  · simpa only [map_mul,map_sub,map_smul,hg] using congrArg f h.commutator

end CatLib.QuantumSL2
