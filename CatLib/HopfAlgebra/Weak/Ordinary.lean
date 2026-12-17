/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-12 14:21:28 +08:00
-/
module

public import CatLib.HopfAlgebra.Weak.Unital
public import Mathlib.RingTheory.HopfAlgebra.Convolution

/-! # Ordinary Hopf algebras are weak Hopf algebras

The weak unit and counit relations are immediate from the corresponding
strong axioms. The regularity equation for S follows by convolution.
This gives the forward implication of EGNO Exercise 7.23.2(ii).
-/

@[expose] public section
noncomputable section
namespace CatLib
open TensorProduct WeakBialgebra HopfAlgebra
variable (k A : Type*) [Field k] [Ring A]
local notation "Δ" => Coalgebra.comul (R := k) (A := A)
local notation "ε" => Coalgebra.counit (R := k) (A := A)

section Bialgebra
variable [Bialgebra k A]

theorem WeakBialgebra.counitPair_comm (f h : A) (t : A ⊗[k] A) :
    counitPair k A f h (TensorProduct.comm k A A t) = counitPair k A f h t := by
  induction t using TensorProduct.inductionOn with
  | add _ _ ha hb => simp only [map_add, ha, hb]
  | tmul u v =>
    simp only [comm_tmul, counitPair_tmul, Bialgebra.counit_mul]
    ac_rfl

theorem WeakBialgebra.counitPair_comul (f g h : A) :
    counitPair k A f h ((Δ) g) = (ε) (f * g * h) := by
  have aux (t : A ⊗[k] A) :
      counitPair k A f h t = (ε) f * (ε) (TensorProduct.lid k A ((ε).rTensor A t)) * (ε) h := by
    induction t using TensorProduct.inductionOn with
    | add _ _ ha hb => simp only [map_add, ha, hb, mul_add, add_mul]
    | tmul u v =>
      simp only [counitPair_tmul, Bialgebra.counit_mul, LinearMap.rTensor_tmul, lid_tmul,
        map_smul, smul_eq_mul, mul_assoc]
  rw [aux, Coalgebra.rTensor_counit_comul, lid_tmul, one_smul, Bialgebra.counit_mul,
    Bialgebra.counit_mul]

/-- A bialgebra satisfies all the weak bialgebra axioms. -/
theorem IsWeakBialgebra.ofBialgebra : IsWeakBialgebra k A where
  comul_mul := Bialgebra.comul_mul
  comul_one_left := by
    simp only [Bialgebra.comul_one, Algebra.TensorProduct.one_def, LinearMap.rTensor_tmul,
      assoc_symm_tmul, Algebra.TensorProduct.tmul_mul_tmul, one_mul]
  comul_one_right := by
    simp only [Bialgebra.comul_one, Algebra.TensorProduct.one_def, LinearMap.rTensor_tmul,
      assoc_symm_tmul, Algebra.TensorProduct.tmul_mul_tmul, one_mul]
  counit_mul f g h := (counitPair_comul k A f g h).symm
  counit_mul_flip f g h := by rw [counitPair_comm, counitPair_comul]

end Bialgebra

/-- Ordinary antipode axioms imply all three weak antipode axioms. -/
theorem IsWeakAntipode.ofHopfAlgebra [HopfAlgebra k A] :
    IsWeakAntipode k A (antipode k) where
  id_mul_antipode x := by
    rw [target_of_comul_one Bialgebra.comul_one, mul_antipode_lTensor_comul_apply]
  antipode_mul_id x := by
    rw [source_of_comul_one Bialgebra.comul_one, mul_antipode_rTensor_comul_apply]
  antipode_mul_id_mul_antipode x := by
    rw [LinearMap.map_rTensor]
    let s := WithConv.toConv (antipode k (A := A))
    change antipode k x = (s * WithConv.toConv LinearMap.id * s).ofConv x
    rw [show s * WithConv.toConv LinearMap.id = 1 from LinearMap.antipode_mul_id, one_mul]

theorem IsWeakHopfAlgebra.ofHopfAlgebra [HopfAlgebra k A] :
    IsWeakHopfAlgebra k A (antipode k) :=
  ⟨IsWeakBialgebra.ofBialgebra k A, IsWeakAntipode.ofHopfAlgebra k A⟩

end CatLib
