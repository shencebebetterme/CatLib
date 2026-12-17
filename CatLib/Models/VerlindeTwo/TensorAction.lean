/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-12 19:37:59 +08:00
-/
module

public import CatLib.Models.VerlindeTwo.Alcove

/-! # Tensor products of the quantum sl₂ modules

The tensor action factors through the actual coproduct of 5.6.2.
It is enough to check an intertwining equation on the generators.
-/

@[expose] public section
noncomputable section
namespace CatLib.VerlindeTwo
open Matrix QuantumSL2Generator TensorProduct
open scoped Kronecker TensorProduct
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 600000

variable {k : Type} [Field k] [CharZero k] {q : k} (hq : IsPrimitiveRoot q 8)
local notation "U" => QuantumSL2 (parameter hq)

def tensorMatrix (a b : Weight) :
    (U) ⊗[k] (U) →ₐ[k] Matrix (BasisIndex a × BasisIndex b) (BasisIndex a × BasisIndex b) k := by
  let m : Matrix (BasisIndex a) (BasisIndex a) k →ₗ[k]
      Matrix (BasisIndex b) (BasisIndex b) k →ₗ[k]
      Matrix (BasisIndex a × BasisIndex b) (BasisIndex a × BasisIndex b) k :=
    Matrix.kroneckerBilinear
  let l := TensorProduct.lift (m.compl₁₂ (representation hq a).toLinearMap
    (representation hq b).toLinearMap)
  have e (x y : U) : l (x ⊗ₜ[k] y) = representation hq a x ⊗ₖ representation hq b y := rfl
  refine AlgHom.ofLinearMap l ?_ ?_
  · rw [Algebra.TensorProduct.one_def, e, map_one, map_one, one_kronecker_one]
  · intro x y
    induction x using TensorProduct.inductionOn with
    | add x z i j => rw [add_mul, map_add, map_add, add_mul,i,j]
    | tmul x z =>
      induction y using TensorProduct.inductionOn with
      | add y w i j => rw [mul_add, map_add, map_add, mul_add,i,j]
      | tmul y w =>
        rw [Algebra.TensorProduct.tmul_mul_tmul, e, e, e, map_mul, map_mul, mul_kronecker_mul]

def tensorRepresentation (a b : Weight) : (U) →ₐ[k]
    Matrix (BasisIndex a × BasisIndex b) (BasisIndex a × BasisIndex b) k :=
  (tensorMatrix hq a b).comp (QuantumSL2.coproduct (parameter hq))

theorem tensorRepresentation_gen (a b : Weight) (g : QuantumSL2Generator) :
    tensorRepresentation hq a b (QuantumSL2.gen (parameter hq) g) = pairAction q a b g := by
  have e (x y : U) : tensorMatrix hq a b (x ⊗ₜ[k] y) =
      representation hq a x ⊗ₖ representation hq b y := rfl
  rw [tensorRepresentation,AlgHom.comp_apply,QuantumSL2.coproduct_gen]
  cases g <;> simp only [QuantumSL2.delta,pairAction,map_add,e,representation_gen,map_one]

omit [CharZero k] in
theorem intertwines_of_gen {I J : Type} [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J]
    (A : (U) →ₐ[k] Matrix I I k) (B : (U) →ₐ[k] Matrix J J k) (m : Matrix I J k)
    (h : ∀ g, A (QuantumSL2.gen (parameter hq) g) * m =
      m * B (QuantumSL2.gen (parameter hq) g)) (x : U) : A x * m = m * B x := by
  have hx : x ∈ Algebra.adjoin k (Set.range (QuantumSL2.gen (parameter hq))) := by
    rw [QuantumSL2.adjoin_range_gen]
    trivial
  induction hx using Algebra.adjoin_induction with
  | mem _ hx => obtain ⟨g,rfl⟩ := hx; exact h g
  | algebraMap r => simp [Algebra.algebraMap_eq_smul_one]
  | add x y _ _ i j => rw [map_add,map_add,Matrix.add_mul,Matrix.mul_add,i,j]
  | mul x y _ _ i j =>
    rw [map_mul,map_mul,Matrix.mul_assoc,j,← Matrix.mul_assoc,i,Matrix.mul_assoc]

end CatLib.VerlindeTwo
