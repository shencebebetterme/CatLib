/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-07 16:48:57 +08:00
-/
module

public import CatLib.TensorCategory.FiniteTensor
public import Mathlib.RingTheory.Bialgebra.MonoidAlgebra

/-! # The integral of a finite group algebra -/

@[expose] public section
open MonoidAlgebra
namespace CatLib

/-- The sum of the group elements is simultaneously a left and a right integral
in the group algebra of a finite group, in every characteristic (EGNO 6.5.2). -/
theorem groupAlgebra_sum_mem_integrals (k G : Type*) [Field k] [Group G] [Fintype G] :
    let t : MonoidAlgebra k G := ∑ g : G, single g 1
    let ε := Bialgebra.counitAlgHom k (MonoidAlgebra k G)
    t ∈ leftIntegrals ε ⊓ rightIntegrals ε := by
  classical
  intro t ε
  suffices h : ∀ x : MonoidAlgebra k G, x * t = ε x • t ∧ t * x = ε x • t from
    ⟨fun x => (h x).1, fun x => (h x).2⟩
  intro x
  induction x using MonoidAlgebra.induction_linear with
  | zero => simp
  | add x y hx hy => simp only [add_mul, mul_add, map_add, add_smul, hx.1, hx.2, hy.1, hy.2, and_self]
  | single g r =>
    have aug : ε (single g r) = r := MonoidAlgebra.counit_single g r
    simp only [aug, t, Finset.mul_sum, Finset.sum_mul, MonoidAlgebra.single_mul_single,
      mul_one, one_mul, Finset.smul_sum, MonoidAlgebra.smul_single, smul_eq_mul]
    exact ⟨Equiv.sum_comp (Equiv.mulLeft g) (fun h => single h r),
      Equiv.sum_comp (Equiv.mulRight g) (fun h => single h r)⟩

end CatLib
