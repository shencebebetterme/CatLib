/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-12 03:54:34 +08:00
-/
module
public import CatLib.HopfAlgebra.FiniteModuleRep.FiniteRigid

public import CatLib.HopfAlgebra.SemisimpleFourth
public import CatLib.FusionCategory.Finiteness.HopfFusionTables
public import CatLib.FusionCategory.Sphericalization.PerronConjugate
public import CatLib.TensorCategory.Tannaka.FiberDimension
public import CatLib.HopfAlgebra.FiniteModuleRep.RingCategory
public import Mathlib.RingTheory.Flat.Basic

/-! # Involutivity from pseudo-unitarity of the representation category

The normalized trace in the complex representation category gives the ordinary
dimension of the regular module. Since the fourth antipode is the identity,
half the difference of the identity and the squared antipode projects onto
its negative eigenspace. This projection has trace zero.
-/

@[expose] public section
noncomputable section
namespace CatLib.IntegralPairing
open Module Coalgebra HopfAlgebra CategoryTheory FiniteModuleRep
open scoped TensorProduct
set_option backward.isDefEq.respectTransparency false

/-- In characteristic zero an involution of maximal trace is the identity. -/
theorem involution_eq_one_of_trace {k V : Type*} [Field k] [CharZero k]
    [AddCommGroup V] [Module k V] [FiniteDimensional k V] (T : Module.End k V)
    (sq : T ^ 2 = 1) (tr : LinearMap.trace k V T = (finrank k V : k)) : T = 1 := by
  let P := (2 : k)⁻¹ • (1 - T)
  have eq : (1 - T) * (1 - T) = (2 : k) • (1 - T) := by
    rw [sub_mul,mul_sub,one_mul,one_mul,mul_sub,mul_one,← pow_two,sq,two_smul]
    abel
  have idem : IsIdempotentElem P := by
    change ((2 : k)⁻¹ • (1 - T)) * ((2 : k)⁻¹ • (1 - T)) = _
    rw [smul_mul_assoc,mul_smul_comm,eq,smul_smul,smul_smul,mul_assoc,inv_mul_cancel₀ (two_ne_zero : (2:k) ≠ 0),mul_one]
  have trace : LinearMap.trace k V P = 0 := by
    simp only [P,map_smul,map_sub,LinearMap.trace_one,tr,sub_self,smul_zero]
  exact (sub_eq_zero.mp ((smul_eq_zero.mp (LinearMap.IsIdempotentElem.eq_zero_of_trace_eq_zero idem trace)).resolve_left
    (inv_ne_zero (two_ne_zero : (2:k) ≠ 0)))).symm

section Complex
variable (H : Type*) [Ring H] [HopfAlgebra ℂ H] [FiniteDimensional ℂ H] [IsSemisimpleRing H]
local notation "RepH" => FiniteModuleRep ℂ H
attribute [local instance] CatLib.FiniteModuleRep.finiteRigid
attribute [local instance] semisimpleFusion

/-- The trace of the squared antipode of a complex semisimple Hopf algebra
is the ordinary vector-space dimension of the algebra. -/
theorem trace_antipode_sq_eq_finrank_complex :
    LinearMap.trace ℂ H (antipode ℂ ^ 2) = (finrank ℂ H : ℂ) := by
  let : Finite (SimpleClass RepH) := FiniteAbelianCategory.finite_simples (k := ℂ)
  let := Fintype.ofFinite (SimpleClass RepH)
  have dims (X : RepH) : fusionFPDim ℂ X = (finrank ℂ X.V : ℝ) :=
    fusionFPDim_eq_finrank_of_tensorFunctor (forget ℂ H) (fun _ => inferInstance) X
  have global : fusionGlobalFPDim (C := RepH) ℂ = (finrank ℂ H : ℝ) := by
    rw [fusionGlobalFPDim_eq_sum]
    rw [finrank_eq_sum_simple_sq ℂ H]
    push_cast
    exact Finset.sum_congr rfl fun i _ => congrArg (· ^ 2) (dims i.rep)
  have integral : IsWeaklyIntegralFusion (C := RepH) ℂ := ⟨(finrank ℂ H : ℤ), by exact_mod_cast global⟩
  obtain ⟨s,hs⟩ := IntrinsicSphericalization.pseudoUnitary_of_weaklyIntegral (C := RepH) integral
  rw [trace_antipode_sq_eq_categoricalDim ℂ H s,hs,global]
  norm_cast

/-- EGNO 9.6.7 over the complex field. -/
theorem antipode_sq_eq_one_complex : (antipode ℂ (A := H)) ^ 2 = 1 := by
  apply involution_eq_one_of_trace _ _ (trace_antipode_sq_eq_finrank_complex H)
  rw [← pow_mul]
  exact antipode_four_of_semisimple_charZero ℂ H
end Complex

variable (k K H : Type*) [Field k] [Field K] [Algebra k K] [Ring H] [HopfAlgebra k H]

/-- Involutivity of the antipode descends along any field extension. -/
theorem antipode_sq_eq_one_of_baseChange
    (h : antipode K (A := K ⊗[k] H) ^ 2 = 1) : (antipode k (A := H)) ^ 2 = 1 := by
  refine LinearMap.ext fun x => ?_
  apply Module.Flat.tensorProduct_mk_injective k H K
  simpa [pow_two,TensorProduct.antipode_def] using LinearMap.congr_fun h ((1 : K) ⊗ₜ[k] x)

/-- The Larson–Radford conclusion over any field equipped with an embedding
into the complex numbers. -/
theorem antipode_sq_eq_one_of_complexAlgebra [Algebra k ℂ] [FiniteDimensional k H] [IsSemisimpleRing H] :
    antipode k (A := H) ^ 2 = 1 := by
  let := isSemisimpleRing_baseChange k ℂ H
  exact antipode_sq_eq_one_of_baseChange k ℂ H (antipode_sq_eq_one_complex (ℂ ⊗[k] H))

end CatLib.IntegralPairing
