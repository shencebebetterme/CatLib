/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-27 15:01:12 +08:00
-/
module

public import Mathlib.LinearAlgebra.Matrix.ToLin
public import Mathlib.LinearAlgebra.Matrix.Symmetric
public import Mathlib.LinearAlgebra.Dual.Lemmas
public import Mathlib.Algebra.Module.ZMod
public import Mathlib.Algebra.BigOperators.Pi
public import Mathlib.FieldTheory.Finite.Basic

/-! # The diagonal of a symmetric binary matrix lies in its image

Over the binary field the quadratic evaluation of a symmetric matrix is
linear, with coefficient vector its diagonal. Every functional annihilating
the image therefore annihilates the diagonal.
-/

@[expose] public section
namespace Matrix
variable {ι : Type*} [Fintype ι] {A : Matrix ι ι (ZMod 2)}

/-- In characteristic two only the diagonal remains on the self-pairing. -/
theorem IsSymm.binary_self_pairing (ha : A.IsSymm) (x : ι → ZMod 2) :
    x ⬝ᵥ (A *ᵥ x) = x ⬝ᵥ A.diag := by
  classical
  let q : (ι → ZMod 2) →+ ZMod 2 := {
    toFun y := y ⬝ᵥ (A *ᵥ y)
    map_zero' := by simp
    map_add' := fun y z => by
      have eq : y ⬝ᵥ (A *ᵥ z) = z ⬝ᵥ (A *ᵥ y) := by
        rw [dotProduct_mulVec, ← mulVec_transpose, ha.eq, dotProduct_comm]
      rw [mulVec_add, add_dotProduct, dotProduct_add, dotProduct_add, eq]
      have dbl : ∀ t : ZMod 2, t + t = 0 := by decide
      rw [add_assoc, ← add_assoc (z ⬝ᵥ (A *ᵥ y)), dbl, zero_add] }
  change q x = _
  conv_lhs => rw [pi_eq_sum_univ' x, map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  change (x i • Pi.single i (1 : ZMod 2)) ⬝ᵥ (A *ᵥ (x i • Pi.single i (1 : ZMod 2))) = _
  rw [mulVec_smul, smul_dotProduct, dotProduct_smul, mulVec_single_one, single_dotProduct,
    one_mul, col_apply, diag_apply, smul_eq_mul, smul_eq_mul, ← mul_assoc,
    (show ∀ t : ZMod 2, t * t = t by decide) (x i)]

/-- A symmetric linear system over the binary field always has a characteristic vector. -/
theorem IsSymm.exists_mulVec_eq_diag (ha : A.IsSymm) :
    ∃ x, A *ᵥ x = A.diag := by
  classical
  change A.diag ∈ LinearMap.range A.mulVecLin
  apply (Subspace.forall_mem_dualAnnihilator_apply_eq_zero_iff _ _).mp
  intro f hf
  let y : ι → ZMod 2 := fun i => f (Pi.single i 1)
  have eval (v : ι → ZMod 2) : f v = v ⬝ᵥ y := by
    conv_lhs => rw [pi_eq_sum_univ' v]
    simp only [map_sum, map_smul, smul_eq_mul]
    rfl
  have hy : A *ᵥ y = 0 := by
    funext i
    have h := (Submodule.mem_dualAnnihilator _).mp hf _ ⟨Pi.single i 1, rfl⟩
    rw [eval, mulVecLin_apply, mulVec_single_one] at h
    change (∑ j, A i j * y j) = 0
    simpa only [dotProduct, col_apply, ha.apply i] using h
  rw [eval, dotProduct_comm, ← ha.binary_self_pairing y, hy, dotProduct_zero]

end Matrix
