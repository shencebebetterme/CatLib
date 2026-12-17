/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-12 13:55:50 +08:00
-/
module

public import CatLib.HopfAlgebra.Quantum.Bialgebra
public import CatLib.HopfAlgebra.Quantum.SerreAntipode

/-! # The antipode for a symmetrizable Cartan datum (EGNO 5.7.2) -/

@[expose] public section
noncomputable section
namespace CatLib.QuantumGroup
set_option backward.isDefEq.respectTransparency false
variable {k ι : Type*} [Field k] (D : Datum k ι)
open MulOpposite

/-- The values of S, before passing to the opposite algebra. -/
def antipodeValue : Generator ι → U D
  | .E i => -(E D i * Kinv D i)
  | .F i => -(K D i * F D i)
  | .K i => Kinv D i
  | .Kinv i => K D i

def antiGen (a : Generator ι) : (U D)ᵐᵒᵖ := op (antipodeValue D a)

theorem anti_commutator (i : ι) :
    K D i * F D i * (E D i * Kinv D i) - E D i * Kinv D i * (K D i * F D i) =
      D.coeff i • (Kinv D i - K D i) := by
  have e : K D i * F D i * (E D i * Kinv D i) = F D i * E D i := by
    have h := congrArg (nodeMap D i) (QuantumSL2.conjugate_FE (D.param i))
    simp only [map_mul, nodeMap_gen] at h
    exact h
  rw [e, mul_assoc (E D i), ← mul_assoc (Kinv D i), Kinv_mul_K, one_mul,
    ← neg_sub, commutator, ← smul_neg (D.coeff i) (K D i - Kinv D i), neg_sub]

theorem anti_cross {i j : ι} (h : i ≠ j) :
    K D j * F D j * (E D i * Kinv D i) = E D i * Kinv D i * (K D j * F D j) := by
  calc
    _ = K D j * E D i * (F D j * Kinv D i) := by
      rw [← mul_assoc, mul_assoc _ (F D j), ← E_mul_F D h]
      simp only [mul_assoc]
    _ = _ := by
      rw [K_mul_E, F_mul_Kinv, smul_mul_assoc, mul_smul_comm, smul_smul, D.w_symm j i,
        mul_inv_cancel₀ (D.w_ne_zero _ _), one_smul]
      rw [mul_assoc, ← mul_assoc (K D j), ← Kinv_mul_K_other, mul_assoc, mul_assoc]

theorem anti_serre_E {i j : ι} (h : i ≠ j) :
    serre (D.param i) (D.mult i j) (antiGen D (.E i)) (antiGen D (.E j)) = 0 := by
  apply serre_antipode (D.param i) (E D i) (E D j) (Kinv D i) (Kinv D j) _ (torus_inv D i j)
  · rw [Kinv_mul_E, D.w_inv, D.diag]
  · rw [Kinv_mul_E, D.w_inv, D.neg_mult h]
  · rw [Kinv_mul_E, D.w_symm j i, D.w_inv, D.neg_mult h]
  · exact serre_E D h

theorem anti_serre_F {i j : ι} (h : i ≠ j) :
    serre (D.param i) (D.mult i j) (antiGen D (.F i)) (antiGen D (.F j)) = 0 := by
  apply serre_antipode_left (D.param i) (F D i) (F D j) (K D i) (K D j) _ (torus D i j)
    _ _ _ _ (K_mul_F D j j) (serre_F D h)
  · rw [K_mul_F, D.w_inv, D.diag]
  · rw [K_mul_F, D.w_inv, D.neg_mult h]
  · rw [K_mul_F, D.w_symm j i, D.w_inv, D.neg_mult h]

theorem anti_relations : Relations D (antiGen D) where
  inv_right i := congrArg op (K_mul_Kinv D i)
  inv_left i := congrArg op (Kinv_mul_K D i)
  torus i j := congrArg op (torus_inv D j i)
  pos i j := by
    apply unop_injective
    change -(E D j * Kinv D j) * Kinv D i = D.w i j • (Kinv D i * -(E D j * Kinv D j))
    rw [neg_mul (E D j * Kinv D j) (Kinv D i), mul_neg (Kinv D i) (E D j * Kinv D j),
      smul_neg (D.w i j) _, mul_assoc, torus_inv D j i, ← mul_assoc, E_mul_Kinv,
      smul_mul_assoc, mul_assoc]
  neg i j := by
    apply unop_injective
    change -(K D j * F D j) * Kinv D i = (D.w i j)⁻¹ • (Kinv D i * -(K D j * F D j))
    rw [neg_mul (K D j * F D j) (Kinv D i), mul_neg (Kinv D i) (K D j * F D j),
      smul_neg (D.w i j)⁻¹ _, mul_assoc, F_mul_Kinv, mul_smul_comm,
      ← mul_assoc, ← Kinv_mul_K_other, mul_assoc]
  comm i := by
    apply unop_injective
    simp only [antiGen, antipodeValue, unop_sub, unop_smul, unop_mul, unop_op]
    rw [neg_mul_neg (K D i * F D i) (E D i * Kinv D i),
      neg_mul_neg (E D i * Kinv D i) (K D i * F D i)]
    exact anti_commutator D i
  cross i j h := by
    apply unop_injective
    simp only [antiGen, antipodeValue, unop_mul, unop_op]
    rw [neg_mul_neg (K D j * F D j) (E D i * Kinv D i),
      neg_mul_neg (E D i * Kinv D i) (K D j * F D j)]
    exact anti_cross D h
  serreE _ _ h := anti_serre_E D h
  serreF _ _ h := anti_serre_F D h

/-- The antihomomorphism defined by the antipode formulas. -/
def antiHom : U D →ₐ[k] (U D)ᵐᵒᵖ := lift D _ (anti_relations D)

@[simp] theorem antiHom_gen (a : Generator ι) :
    antiHom D (gen D a) = op (antipodeValue D a) := lift_gen _ _ _ _

/-- The two convolution identities reduce to the Chevalley generators. -/
instance hopfAlgebra : HopfAlgebra k (U D) := by
  refine HopfAlgebra.ofAntipodeOfAdjoin (antiHom D) (adjoin_range_gen D) ?_ ?_
  · rintro _ ⟨a, rfl⟩
    cases a <;> simp only [comul_gen, counit_gen, delta, epsilon, map_add,
      LinearMap.rTensor_tmul, LinearMap.mul'_apply, LinearMap.comp_apply,
      AlgHom.toLinearMap_apply, antiHom_gen, Algebra.linearMap_apply, map_one, map_zero,
      antipodeValue]
    · rename_i i
      change -(E D i * Kinv D i) * K D i + 1 * E D i = 0
      rw [neg_mul (E D i * Kinv D i) (K D i), mul_assoc, Kinv_mul_K, mul_one, one_mul, neg_add_cancel]
    · rename_i i
      change -(K D i * F D i) * 1 + K D i * F D i = 0
      rw [mul_one, neg_add_cancel]
    · exact Kinv_mul_K _ _
    · exact K_mul_Kinv _ _
  · rintro _ ⟨a, rfl⟩
    cases a <;> simp only [comul_gen, counit_gen, delta, epsilon, map_add,
      LinearMap.lTensor_tmul, LinearMap.mul'_apply, LinearMap.comp_apply,
      AlgHom.toLinearMap_apply, antiHom_gen, Algebra.linearMap_apply, map_one, map_zero,
      antipodeValue]
    · rename_i i
      change E D i * Kinv D i + 1 * -(E D i * Kinv D i) = 0
      rw [one_mul, add_neg_cancel]
    · rename_i i
      change F D i * 1 + Kinv D i * -(K D i * F D i) = 0
      rw [mul_one, mul_neg (Kinv D i) (K D i * F D i), ← mul_assoc, Kinv_mul_K, one_mul, add_neg_cancel]
    · exact K_mul_Kinv _ _
    · exact Kinv_mul_K _ _

@[simp] theorem antipode_gen (a : Generator ι) :
    HopfAlgebra.antipode k (gen D a) = antipodeValue D a :=
  congrArg unop (antiHom_gen D a)

end CatLib.QuantumGroup
