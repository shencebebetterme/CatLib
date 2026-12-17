/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-10 12:46:40 +08:00
-/
module

public import CatLib.HopfAlgebra.Quantum.TwistedDoubleAntipode

/-! # The twisted quantum double as a quasi-Hopf algebra

The evaluation element α = 1 and coevaluation element β = ∑_g ω(g,g⁻¹,g)p_g
satisfy the two antipode contractions and both triangle identities.
-/

@[expose] public section
noncomputable section
namespace CatLib.TwistedDouble
open TensorProduct QuasiBialgebra
open scoped BigOperators Classical
variable {G k : Type*} [Group G] [Fintype G] [Field k] {ω : G → G → G → kˣ}
  (h : IsAssociatorCocycle ω) (n : IsNormalizedAssociator ω)
local notation "D" => Algebra h n
local notation "E" => basis h n
local notation "P" => (fun g : G => E (g,1))
local notation "S" => QuasiBialgebra.unopAntipode (k := k) (H := D) (antipode h n)
local notation "β" => coevaluationElement h n
local notation "γ" => conjugationCochain ω

private theorem eval_basis (g x : G) : contract (k := k) (H := D) S (LinearMap.mulLeft k 1)
    (coproduct h n (E (g,x))) = counit h n (E (g,x)) • (1 : D) := by
  rw [coproduct_basis, counit_basis]
  simp only [map_sum, map_smul, contract_tmul, LinearMap.mulLeft_apply, one_mul, antipode_mul_basis]
  by_cases eg : g = 1
  · subst g
    simp only [mul_one, eq_self, ite_true, smul_smul, ← Units.val_mul, mul_inv_cancel,
      Units.val_one, one_smul]
    exact (Equiv.sum_comp ((Equiv.inv G).trans (rightConjugation x).toEquiv) P).trans (sum_basis_one h n)
  · have ne (a : G) : a⁻¹ ≠ a⁻¹*g := by simpa using eg
    simp only [ne, eg, ite_false, smul_zero, Finset.sum_const_zero, zero_smul]

private theorem coeval_basis (g x : G) : contract (k := k) (H := D) (LinearMap.mulRight k β) S
    (coproduct h n (E (g,x))) = counit h n (E (g,x)) • β := by
  rw [coproduct_basis, counit_basis]
  simp only [map_sum, map_smul, contract_tmul, LinearMap.mulRight_apply, basis_mul_coevaluation,
    smul_mul_assoc, basis_mul_antipode]
  by_cases eg : g = 1
  · subst g
    simp only [mul_one, inv_inv, eq_self, ite_true, one_smul, smul_smul,
      coevaluationElement, CompleteOrthogonalIdempotents.diagonal_apply]
    apply Finset.sum_congr rfl
    intro a _
    have eq := congrArg Units.val (conjugationCochain_pivot h n a x)
    simp only [Units.val_mul] at eq
    congr 1
    rw [← mul_assoc, mul_comm _ (↑(ω _ _ _) : k), eq, mul_assoc, ← Units.val_mul, mul_inv_cancel,
      Units.val_one, mul_one]
  · have ne (a : G) : a ≠ (a⁻¹*g)⁻¹ := by
      intro e
      have p := congrArg Inv.inv e
      simp only [inv_inv] at p
      exact eg (by simpa using p.symm)
    simp only [ne, eg, ite_false, smul_zero, Finset.sum_const_zero, zero_smul]

private theorem eval_identity (z : D) :
    contract (k := k) (H := D) S (LinearMap.mulLeft k 1) (coproduct h n z) = counit h n z • (1 : D) := by
  rw [← (basis h n).sum_repr z]
  simp only [map_sum, map_smul, Finset.sum_smul, smul_assoc]
  apply Finset.sum_congr rfl
  rintro ⟨g,x⟩ _
  exact congrArg (_ • ·) (eval_basis h n g x)

private theorem coeval_identity (z : D) :
    contract (k := k) (H := D) (LinearMap.mulRight k β) S (coproduct h n z) = counit h n z • β := by
  rw [← (basis h n).sum_repr z]
  simp only [map_sum, map_smul, Finset.sum_smul, smul_assoc]
  apply Finset.sum_congr rfl
  rintro ⟨g,x⟩ _
  exact congrArg (_ • ·) (coeval_basis h n g x)

private theorem triangle :
    contractThree (k := k) (H := D) (LinearMap.mulRight k β) S (LinearMap.mulLeft k 1)
      (associator h n).val = 1 := by
  rw [associator_val]
  conv_rhs => rw [← sum_basis_one h n]
  simp only [CompleteOrthogonalIdempotents.diagonal_apply, Fintype.sum_prod_type, tripleArrow,
    map_sum, map_smul, contractThree_tmul, LinearMap.mulLeft_apply, LinearMap.mulRight_apply,
    one_mul, antipode_projection, basis_mul_coevaluation, smul_mul_assoc, projection_mul_basis]
  apply Finset.sum_congr rfl
  intro a _
  simp [apply_ite, smul_smul, rightConjugation, eq_comm]
  symm
  rw [Finset.sum_eq_single a⁻¹]
  · simp [projection_mul_basis]
  · intro b _ hb
    have ne : a ≠ b⁻¹ := fun eq => hb (by simp [eq])
    simp [projection_mul_basis, ne]
  · simp

private theorem triangle_inv :
    contractThree (k := k) (H := D) ((LinearMap.mulRight k 1).comp S)
      (LinearMap.mulRight k β) S ((associator h n)⁻¹).val = 1 := by
  rw [associator_inv_val]
  conv_rhs => rw [← sum_basis_one h n]
  simp only [CompleteOrthogonalIdempotents.diagonal_apply, Fintype.sum_prod_type, tripleArrow,
    map_sum, map_smul, contractThree_tmul, LinearMap.comp_apply, LinearMap.mulRight_apply,
    mul_one, antipode_projection, basis_mul_coevaluation, smul_mul_assoc, mul_smul_comm, projection_mul_basis]
  -- Reindex the surviving outer projection by a ↦ a⁻¹.
  conv_rhs => rw [← Equiv.sum_comp (Equiv.inv G) P]
  apply Finset.sum_congr rfl
  intro a _
  have eq := h a a⁻¹ a a⁻¹
  simp only [mul_inv_cancel, inv_mul_cancel, n.left, n.middle, n.right, mul_one] at eq
  simp [apply_ite, smul_smul, rightConjugation, eq_comm, ← Units.val_mul]
  conv_rhs => rw [Finset.sum_comm]
  simp [projection_mul_basis, smul_ite]
  rw [← Units.val_mul, ← eq, Units.val_one, one_smul]

/-- The DPR quasi-antipode has evaluation element 1 and coevaluation element
β = ∑_g ω(g,g⁻¹,g)p_g. -/
def quasiAntipode : QuasiAntipode (quasiBialgebra h n) where
  «S» := antipode h n
  α := 1
  «β» := coevaluationElement h n
  eval_identity := by exact eval_identity h n
  coeval_identity := by exact coeval_identity h n
  triangle := by exact triangle h n
  triangle_inv := by exact triangle_inv h n

/-- For every finite group G, field k, and normalized unit-valued 3-cocycle ω,
the DPR double D^ω(G) is a quasi-Hopf algebra with bijective antipode. -/
theorem isQuasiHopf : (quasiBialgebra h n).IsQuasiHopf :=
  ⟨quasiAntipode h n, antipode_bijective h n⟩

end CatLib.TwistedDouble
