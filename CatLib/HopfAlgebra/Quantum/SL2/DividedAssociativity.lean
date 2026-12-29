/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-12 20:03:46 +08:00
-/
module

public import CatLib.HopfAlgebra.Quantum.SL2.DividedTensor
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma

/-! # Coassociativity for the divided coproduct

Index the two iterated coproducts by triples of orders summing to n.
The scalar in both orders is q^(-(rs+rt+st)), with a power of the
torus on each factor determined by the orders on its left (raising)
or its right (lowering).
-/

@[expose] public section
noncomputable section
namespace CatLib.QuantumSL2
open Matrix QuantumSL2Generator
open scoped Kronecker
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 850000

variable {k : Type} [Field k] {I J M N : Type}

namespace DividedOperators

/-- Reindex both iterated coproducts by the same triples. -/
private theorem sum_triples {P : Type*} [AddCommMonoid P] (n : ℕ)
    (f g : ℕ × ℕ → ℕ × ℕ → P)
    (h : ∀ r s t, f (r+s,t) (r,s) = g (r,s+t) (s,t)) :
    (∑ x ∈ Finset.antidiagonal n, ∑ y ∈ Finset.antidiagonal x.1, f x y) =
      ∑ x ∈ Finset.antidiagonal n, ∑ y ∈ Finset.antidiagonal x.2, g x y := by
  rw [Finset.sum_sigma',Finset.sum_sigma']
  refine Finset.sum_bij'
    (fun x _ => ⟨(x.2.1,x.2.2 + x.1.2),(x.2.2,x.1.2)⟩)
    (fun x _ => ⟨(x.1.1 + x.2.1,x.2.2),(x.1.1,x.2.1)⟩) ?_ ?_ ?_ ?_ ?_
  all_goals
    rintro ⟨⟨i,j⟩,⟨r,s⟩⟩ hx
    simp only [Finset.mem_sigma,Finset.mem_antidiagonal] at hx
    obtain ⟨hn,rfl⟩ := hx
  · exact Finset.mem_sigma.mpr ⟨Finset.mem_antidiagonal.mpr ((add_assoc _ _ _).symm.trans hn),
      Finset.mem_antidiagonal.mpr rfl⟩
  · exact Finset.mem_sigma.mpr ⟨Finset.mem_antidiagonal.mpr ((add_assoc _ _ _).trans hn),
      Finset.mem_antidiagonal.mpr rfl⟩
  · rfl
  · rfl
  · exact h _ _ _

private theorem sum_kronecker {ι : Type*} (S : Finset ι) (f : ι → Matrix I I k)
    (m : Matrix J J k) :
    (∑ i ∈ S, f i) ⊗ₖ m = ∑ i ∈ S, f i ⊗ₖ m := by
  ext i j
  simp [Matrix.sum_apply,Finset.sum_mul]

private theorem kronecker_sum {ι : Type*} (S : Finset ι) (f : ι → Matrix J J k)
    (m : Matrix I I k) :
    m ⊗ₖ (∑ i ∈ S, f i) = ∑ i ∈ S, m ⊗ₖ f i := by
  ext i j
  simp [Matrix.sum_apply,Finset.mul_sum]

private theorem coefficient_assoc (u : kˣ) (r s t : ℕ) :
    QuantumGroup.weight u (-((r+s : ℕ) : ℤ) * t) * QuantumGroup.weight u (-(r : ℤ) * s) =
      QuantumGroup.weight u (-(r : ℤ) * ((s+t : ℕ) : ℤ)) *
        QuantumGroup.weight u (-(s : ℤ) * t) := by
  rw [← QuantumGroup.weight_add,← QuantumGroup.weight_add]
  congr 1
  push_cast
  ring

variable [Fintype I] [Fintype J] [Fintype M]
    [DecidableEq I] [DecidableEq J] [DecidableEq M]

/-- Coassociativity holds for every order, including orders at and beyond the wall. -/
theorem tensor_t_assoc (u : kˣ) (A : DividedOperators k I) (B : DividedOperators k J)
    (C : DividedOperators k M) (d : RootOperator) (n : ℕ) :
    (tensor u A (tensor u B C)).t d n =
      ((tensor u (tensor u A B) C).t d n).submatrix
        (Equiv.prodAssoc I J M).symm (Equiv.prodAssoc I J M).symm := by
  symm
  ext i j
  cases d <;>
    simp only [tensor,term,QuantumSL2.tensor,Matrix.mul_sum,sum_kronecker,
      kronecker_sum,Finset.smul_sum,Matrix.submatrix_apply,Matrix.sum_apply] <;>
    apply sum_triples <;> intro r s t <;>
    simp only [kronecker_pow,Matrix.mul_smul,← mul_kronecker_mul,smul_kronecker,
      kronecker_smul,smul_smul,coefficient_assoc,← Matrix.mul_assoc,← pow_add,
      Matrix.smul_apply,Matrix.kroneckerMap_apply,Equiv.prodAssoc_symm_apply,mul_assoc]
  rw [add_comm t s]

end DividedOperators

namespace DividedIntertwines

variable [Fintype I] [Fintype J] [Fintype M] [Fintype N]
    [DecidableEq I] [DecidableEq J] [DecidableEq M]
    {A : DividedOperators k I} {B : DividedOperators k J}
    {C : DividedOperators k M} {D : DividedOperators k N} {u : kˣ}

theorem associate {v : Matrix ((I × J) × M) N k}
    (h : DividedIntertwines (DividedOperators.tensor u (DividedOperators.tensor u A B) C) D v) :
    DividedIntertwines (DividedOperators.tensor u A (DividedOperators.tensor u B C)) D
      (v.submatrix (Equiv.prodAssoc I J M).symm _root_.id) where
  basic := h.basic.associate
  powers d n := by
    let e := (Equiv.prodAssoc I J M).symm
    rw [DividedOperators.tensor_t_assoc,submatrix_mul_equiv,h.powers,
      submatrix_mul _ _ e _root_.id _root_.id Function.bijective_id]
    rfl
  weights i j hij := by
    change A.wt i.1 + (B.wt i.2.1 + C.wt i.2.2) = D.wt j
    rw [← add_assoc]
    exact h.weights ((i.1,i.2.1),i.2.2) j hij

end DividedIntertwines
end CatLib.QuantumSL2
