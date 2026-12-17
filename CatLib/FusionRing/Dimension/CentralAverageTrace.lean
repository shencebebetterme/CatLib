/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-12 03:43:24 +08:00
-/
module

public import CatLib.FusionRing.Dimension.CentralAverageRational
public import Mathlib.LinearAlgebra.Trace
public import Mathlib.LinearAlgebra.TensorProduct.Lift
public import Mathlib.FieldTheory.IntermediateField.Basic

/-! # Recovering representation traces from central averages

Cyclicity identifies the trace of an average with the trace after multiplication
by the Casimir. This multiplication becomes surjective over ℚ, so a rational
subspace containing the traces of all averages contains every trace.
-/

@[expose] public section
noncomputable section
namespace CatLib.BasedRingData
open Module TensorProduct
open scoped TensorProduct Classical
variable {I A : Type*} [Ring A] [Fintype I] (B : BasedRingData I A)
    {k V : Type*} [Field k] [CharZero k] [AddCommGroup V] [Module k V]
    (ρ : A →+* Module.End k V)

omit [CharZero k] in
theorem trace_centralAverage (x : A) :
    LinearMap.trace k V (ρ (B.centralAverage x)) = LinearMap.trace k V (ρ (x * B.centralAverage 1)) := by
  simp only [centralAverage,mul_one,Finset.mul_sum,map_sum,map_mul]
  calc
    _ = ∑ i, LinearMap.trace k V (ρ x * (ρ (B.basis (B.dual i)) * ρ (B.basis i))) := by
      apply Finset.sum_congr rfl
      intro i _
      rw [mul_assoc,LinearMap.trace_mul_comm,mul_assoc]
    _ = ∑ i, LinearMap.trace k V (ρ x * (ρ (B.basis (B.dual i)) * ρ (B.basis (B.dual (B.dual i))))) :=
      Finset.sum_congr rfl fun i _ => by rw [B.dual_involutive i]
    _ = _ := Equiv.sum_comp B.dual (fun i => LinearMap.trace k V (ρ x * (ρ (B.basis i) * ρ (B.basis (B.dual i)))))

/-- This trace descent works for all representations, without requiring
irreducibility of the representation or commutativity of the based ring. -/
theorem trace_mem_of_centralAverage (U : Submodule ℚ k)
    (h : ∀ x, LinearMap.trace k V (ρ (B.centralAverage x)) ∈ U) (a : A) :
    LinearMap.trace k V (ρ a) ∈ U := by
  let m := LinearMap.mulRight ℤ (B.centralAverage 1)
  let t := ((LinearMap.trace k V).toAddMonoidHom.comp ρ.toAddMonoidHom).toIntLinearMap
  let : Module.Finite ℤ A := Module.Finite.of_basis B.basis
  let : Flat ℤ ℚ := IsLocalization.flat ℚ (nonZeroDivisors ℤ)
  have inj : Function.Injective (m.baseChange ℚ) := Flat.lTensor_preserves_injective_linearMap m B.mul_centralAverage_one_injective
  obtain ⟨v,hv⟩ := (LinearMap.injective_iff_surjective (f := m.baseChange ℚ)).mp inj ((1 : ℚ) ⊗ₜ[ℤ] a)
  change t a ∈ U
  rw [← t.liftBaseChange_one_tmul ℚ, ← hv]
  clear hv
  induction v using TensorProduct.inductionOn with
  | add x y hx hy => simpa only [map_add] using U.add_mem hx hy
  | tmul q x =>
    rw [LinearMap.baseChange_tmul,LinearMap.liftBaseChange_tmul]
    apply U.smul_mem
    exact B.trace_centralAverage ρ x ▸ h x

end CatLib.BasedRingData

