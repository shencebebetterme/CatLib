/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-12 02:47:57 +08:00
-/
module

public import Mathlib.LinearAlgebra.Trace
public import Mathlib.LinearAlgebra.Pi

/-! # Traces of blockwise maps and inner automorphisms -/

@[expose] public section
noncomputable section
namespace CatLib
set_option backward.isDefEq.respectTransparency false
open Module LinearMap TensorProduct
variable {k : Type*} [Field k]

/-- The trace of a block-diagonal operator is the sum of the traces of the blocks. -/
theorem trace_piMap {ι : Type*} [Fintype ι] {V : ι → Type*} [∀ i, AddCommGroup (V i)]
    [∀ i, Module k (V i)] [∀ i, FiniteDimensional k (V i)] (t : ∀ i, Module.End k (V i)) :
    trace k (∀ i, V i) (piMap t) = ∑ i, trace k (V i) (t i) := by
  classical
  have e : piMap t = ∑ i, single k V i ∘ₗ (t i ∘ₗ proj i) := by
    refine LinearMap.ext fun x => ?_
    rw [LinearMap.sum_apply]
    exact (sum_single_apply V fun i => t i (x i)).symm
  rw [e, map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [trace_comp_comm', LinearMap.comp_assoc, proj_comp_single_same, LinearMap.comp_id]

/-- Conjugation on End(V) has trace Tr(g) Tr(g⁻¹).
Identify End(V) with V* ⊗ V and apply the tensor product trace formula. -/
theorem trace_conjugation {V : Type*} [AddCommGroup V] [Module k V] [FiniteDimensional k V]
    (g : V ≃ₗ[k] V) :
    trace k (Module.End k V) g.conj.toLinearMap = trace k V g.toLinearMap * trace k V g.symm.toLinearMap := by
  let e := dualTensorHomEquiv k V V
  let f := TensorProduct.map g.symm.toLinearMap.dualMap g.toLinearMap
  have c : e.toLinearMap ∘ₗ f = g.conj.toLinearMap ∘ₗ e.toLinearMap := by
    refine TensorProduct.ext' fun φ v => ?_
    apply LinearMap.ext
    intro x
    change φ (g.symm x) • g v = g (φ (g.symm x) • v)
    rw [map_smul]
  have h : e.conj f = g.conj.toLinearMap := by
    apply LinearMap.ext
    intro x
    obtain ⟨v,rfl⟩ := e.surjective x
    simpa using LinearMap.congr_fun c v
  calc trace k (Module.End k V) g.conj.toLinearMap = trace k (Dual k V ⊗[k] V) f := by
         rw [← h]
         exact @LinearMap.trace_conj' k _ (Dual k V ⊗[k] V) _ _ (Module.End k V) _ _ f e
       _ = _ := by
         rw [show trace k _ f = _ from trace_tensorProduct' g.symm.toLinearMap.dualMap g.toLinearMap]
         change trace k (Dual k V) (Dual.transpose g.symm.toLinearMap) * _ = _
         rw [trace_transpose', mul_comm]

end CatLib
