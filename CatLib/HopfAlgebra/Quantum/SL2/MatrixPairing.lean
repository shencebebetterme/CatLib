/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-29 12:27:40 +08:00
-/
module

public import CatLib.HopfAlgebra.Quantum.SL2.Tilting

/-! # Self-pairings on based tilting modules

For divided-power intertwiners the ordinary inverse-matrix identity gives
both snake identities with the actual permutation constraints.
-/

@[expose] public section
noncomputable section
namespace CatLib.QuantumSL2.Tilting
open CategoryTheory MonoidalCategory Matrix
open scoped Kronecker
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 650000

variable {k : Type} [Field k] {q : kˣ} (X : Tilting q)
local notation "U" => Fin 1
local notation "I" => Generators.Summand.I X

def cupMatrix (p : 𝟙_ (Tilting q) ⟶ X ⊗ X) : Matrix I I k :=
  Matrix.of fun i j => (show Matrix (I × I) U k from p.val) (i,j) 0

def capMatrix (r : X ⊗ X ⟶ 𝟙_ (Tilting q)) : Matrix I I k :=
  Matrix.of fun i j => (show Matrix U (I × I) k from r.val) 0 (i,j)

@[instance_reducible] def selfPairing (p : 𝟙_ (Tilting q) ⟶ X ⊗ X) (r : X ⊗ X ⟶ 𝟙_ (Tilting q))
    (h : capMatrix X r * cupMatrix X p = 1) :
    ExactPairing X X where
  coevaluation' := p
  evaluation' := r
  coevaluation_evaluation' := by
    apply Subtype.ext
    let e := (Equiv.prodAssoc I I I).symm
    let u := Equiv.uniqueProd I U
    let v := Equiv.prodUnique I U
    let M : Matrix I I k := 1
    change ((show Matrix U (I × I) k from r.val) ⊗ₖ M) *
      ((1 : Matrix ((I × I) × I) ((I × I) × I) k).submatrix id e) *
      (M ⊗ₖ (show Matrix (I × I) U k from p.val)) =
      M.submatrix u id * M.submatrix id v
    rw [Matrix.mul_assoc, Matrix.one_submatrix_mul]
    ext ⟨a,i⟩ ⟨j,b⟩
    rw [Subsingleton.elim a (0 : U),Subsingleton.elim b (0 : U)]
    have eq := congrFun (congrFun h j) i
    simp [M,e,u,v,Matrix.mul_apply, Matrix.one_apply, Fintype.sum_prod_type,kroneckerMap_apply,
      mul_ite,ite_mul,cupMatrix,capMatrix] at eq ⊢
    simpa only [eq_comm, mul_comm] using eq
  evaluation_coevaluation' := by
    apply Subtype.ext
    let e := (Equiv.prodAssoc I I I).symm
    let u := Equiv.uniqueProd I U
    let v := Equiv.prodUnique I U
    let M : Matrix I I k := 1
    change (M ⊗ₖ (show Matrix U (I × I) k from r.val)) *
      ((1 : Matrix ((I × I) × I) ((I × I) × I) k).submatrix e id) *
      ((show Matrix (I × I) U k from p.val) ⊗ₖ M) =
      M.submatrix v id * M.submatrix id u
    rw [Matrix.mul_submatrix_one]
    ext ⟨i,a⟩ ⟨b,j⟩
    rw [Subsingleton.elim a (0 : U),Subsingleton.elim b (0 : U)]
    have inv : cupMatrix X p * capMatrix X r = 1 := mul_eq_one_comm.mp h
    have eq := congrFun (congrFun inv i) j
    simp [M,e,u,v,Matrix.mul_apply, Matrix.one_apply, Fintype.sum_prod_type,kroneckerMap_apply,
      mul_ite,ite_mul,cupMatrix,capMatrix] at eq ⊢
    simpa only [eq_comm, mul_comm] using eq

end CatLib.QuantumSL2.Tilting
