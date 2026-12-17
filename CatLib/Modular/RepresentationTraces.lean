/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-12 03:42:27 +08:00
-/
module

public import CatLib.Modular.Verlinde
public import Mathlib.LinearAlgebra.TensorProduct.Basis
public import Mathlib.LinearAlgebra.Trace
public import Mathlib.FieldTheory.IntermediateField.Basic

/-! # All representation traces of a modular datum

Scalar extension of the row ring is the algebra of functions on the columns
of the S-matrix. Its coordinate idempotents decompose every representation,
so its trace is a sum of the column characters with natural multiplicities.
-/

@[expose] public section
noncomputable section
namespace CatLib.ModularDatum
open Module TensorProduct Matrix LinearMap
open scoped TensorProduct Matrix Classical
variable {K I : Type*} [Field K] [Fintype I] [DecidableEq I] (D : ModularDatum K I)

/-- Extending the inclusion of the row ring to the coefficient field. -/
def rowExtension : K ⊗[ℤ] D.rowRing →ₐ[K] (I → K) :=
  Algebra.TensorProduct.lift (Algebra.ofId K _) D.rowRing.subtype.toIntAlgHom
    (fun _ _ => Commute.all _ _)

/-- The nonsingular S-matrix spans every function on the columns. -/
theorem rowExtension_surjective : Function.Surjective D.rowExtension := by
  intro f
  let v := fun j => f j * D.S D.vacuum j
  let w := v ᵥ* D.S⁻¹
  have recover : w ᵥ* D.S = v := by
    rw [show w = v ᵥ* D.S⁻¹ from rfl,vecMul_vecMul,D.S.nonsing_inv_mul (D.S.isUnit_iff_isUnit_det.mp D.invertible_S),vecMul_one]
  refine ⟨∑ i, w i ⊗ₜ[ℤ] D.based.basis i,?_⟩
  ext j
  rw [map_sum,Finset.sum_apply]
  change ∑ i, w i * (D.based.basis i : I → K) j = _
  simp_rw [D.basis_apply,mul_div_assoc']
  rw [← Finset.sum_div,div_eq_iff (D.dim_ne_zero j)]
  exact congrFun recover j

/-- After extending scalars, evaluation at all columns is an algebra
isomorphism onto the full product field. -/
def splitRowAlgebra : K ⊗[ℤ] D.rowRing ≃ₐ[K] (I → K) := by
  let b := D.based.basis.baseChange K
  let : FiniteDimensional K (K ⊗[ℤ] D.rowRing) := Module.Finite.of_basis b
  have dim : finrank K (K ⊗[ℤ] D.rowRing) = finrank K (I → K) := by
    rw [finrank_eq_card_basis b,Module.finrank_fintype_fun_eq_card]
  exact AlgEquiv.ofBijective D.rowExtension
    ⟨(LinearMap.injective_iff_surjective_of_finrank_eq_finrank dim).mpr D.rowExtension_surjective,D.rowExtension_surjective⟩

@[simp] theorem splitRowAlgebra_tmul_one (x : D.rowRing) :
    D.splitRowAlgebra (1 ⊗ₜ[ℤ] x) = x.val := by
  change (1 : I → K) * x.val = _
  rw [one_mul]

/-- Every finite-dimensional representation has a trace which is a sum of
the normalized S-columns with natural multiplicities. -/
theorem trace_eq_sum_columns {V : Type*} [AddCommGroup V] [Module K V] [FiniteDimensional K V]
    (ρ : D.rowRing →+* Module.End K V) :
    ∃ m : I → ℕ, ∀ x : D.rowRing, LinearMap.trace K V (ρ x) = ∑ j, (m j : K) * (x.val j) := by
  let lift : K ⊗[ℤ] D.rowRing →ₐ[K] Module.End K V :=
    Algebra.TensorProduct.lift (Algebra.ofId K _) ρ.toIntAlgHom (fun z a => Algebra.commutes z (ρ a))
  let π := lift.comp D.splitRowAlgebra.symm.toAlgHom
  let v := Pi.basisFun K I
  let e (j : I) := π (v j)
  have idempotent (j : I) : IsIdempotentElem (e j) := by
    apply IsIdempotentElem.map (f := π)
    ext i
    by_cases h : j = i <;> simp [v,Pi.basisFun_apply,h]
  have evaluate (x : D.rowRing) : π x.val = ρ x := by
    change lift (D.splitRowAlgebra.symm x.val) = _
    rw [← D.splitRowAlgebra_tmul_one x,AlgEquiv.symm_apply_apply]
    change (algebraMap K (Module.End K V) 1) * ρ x = _
    simp
  refine ⟨fun j => finrank K (e j).range,fun x => ?_⟩
  rw [← evaluate]
  conv_lhs => rw [← v.sum_repr x.val]
  simp only [map_sum,map_smul,smul_eq_mul]
  exact Finset.sum_congr rfl fun j _ => by rw [mul_comm]; exact congrArg (· * x.val j) (idempotent j).isProj_range.trace

/-- A field containing the S-matrix contains all representation traces
of the integral row ring. -/
theorem trace_mem_of_sMatrix [CharZero K] (E : IntermediateField ℚ K)
    (h : ∀ i j, D.S i j ∈ E) {V : Type*} [AddCommGroup V] [Module K V] [FiniteDimensional K V]
    (ρ : D.rowRing →+* Module.End K V) (x : D.rowRing) : LinearMap.trace K V (ρ x) ∈ E := by
  obtain ⟨m,trace⟩ := D.trace_eq_sum_columns ρ
  rw [trace]
  apply E.sum_mem
  intro j _
  apply E.mul_mem (E.natCast_mem _)
  change D.columnCharacter j x ∈ E
  rw [← D.based.basis.sum_repr x,map_sum]
  apply E.sum_mem
  intro i _
  rw [map_zsmul,D.columnCharacter_basis,zsmul_eq_mul]
  exact E.mul_mem (E.intCast_mem _) (E.div_mem (h i j) (h D.vacuum j))

end CatLib.ModularDatum

