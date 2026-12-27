/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-27 12:15:45 +08:00
-/
module

public import CatLib.Modular.Representation.Calculations
public import CatLib.Modular.VerlindeOver

/-! # Intertwining modular data over the coefficient field

For a rectangular matrix of multiplicities, the vacuum entry of the square
of the S-matrix determines the ratio of the two global dimensions. Reversing
one strand of the Hopf link then preserves the same branching factor, by
orthogonality. This gives both directions of Kirillov–Ostrik, Theorem 4.5,
with positive twists and a dual in the first index, without choosing roots.
-/

@[expose] public section
noncomputable section
namespace CatLib
open CategoryTheory Matrix
set_option backward.isDefEq.respectTransparency false

namespace FusionCenter
open scoped Classical

variable (k : Type*) [Field k] [IsAlgClosed k]
    {C : Type*} [Category* C] [FusionCategory k C] [BraidedCategory C]
    [Fintype (SimpleClass C)] (r : RibbonStructure C)
    {E : Type*} [Category* E] [FusionCategory k E] [BraidedCategory E]
    [Fintype (SimpleClass E)] (l : RibbonStructure E)

/-- If the vacuum branches with multiplicity one, the S-matrix relation
determines the scaling of the global dimension. -/
theorem dimension_of_branching (hr : r.IsModular k) (hl : l.IsModular k)
    {a : k} {B : Matrix (SimpleClass C) (SimpleClass E) k}
    (hu : B (fusionUnitClass k) (fusionUnitClass k) = 1)
    (hS : r.sMatrix k * B = a • (B * l.sMatrix k)) :
    TensorCategory.premodularDim k r.θ = a ^ 2 * TensorCategory.premodularDim k l.θ := by
  have h : r.sMatrix k * r.sMatrix k * B = a ^ 2 • (B * (l.sMatrix k * l.sMatrix k)) := by
    rw [Matrix.mul_assoc, hS, Matrix.mul_smul, ← Matrix.mul_assoc, hS,
      Matrix.smul_mul, Matrix.mul_assoc, smul_smul, sq]
  have e := congrArg (fun M => M (fusionUnitClass k) (fusionUnitClass k)) h
  have dual (i : SimpleClass C) : fusionUnitClass k = fusionDualClass k i ↔
      i = fusionUnitClass k := by
    rw [← (fusionDualClass_involutive (C := C) k).injective.eq_iff,
      fusionDualClass_unit, fusionDualClass_involutive, eq_comm]
  rw [premodularDim_eq_sum_over, premodularDim_eq_sum_over]
  simpa [Matrix.mul_apply (N := B),
    Matrix.mul_apply (M := B), sMatrix_square_over k r hr,
    sMatrix_square_over k l hl, dual, fusionDualClass_unit, ite_mul, mul_ite, hu] using e

end FusionCenter

namespace TensorCategory
variable (k : Type*) [Field k]
    {C : Type*} [Category* C] [Preadditive C] [Linear k C]
    [MonoidalCategory C] [BraidedCategory C] [RightRigidCategory C]
    [Fintype (SimpleClass C)] [DecidableEq (SimpleClass C)]
    {E : Type*} [Category* E] [Preadditive E] [Linear k E]
    [MonoidalCategory E] [BraidedCategory E] [RightRigidCategory E]
    [Fintype (SimpleClass E)] [DecidableEq (SimpleClass E)]
    {θ : 𝟭 C ≅ 𝟭 C} {φ : 𝟭 E ≅ 𝟭 E}

omit [Fintype (SimpleClass C)] [DecidableEq (SimpleClass C)] in
/-- A ribbon twist lets the dual move between the two strands. -/
theorem IsPremodular.dualSMatrix_transpose (h : IsPremodular k θ) :
    (dualSMatrix k θ)ᵀ = dualSMatrix k θ := by
  have := h.1
  ext i j
  rw [Matrix.transpose_apply, dualSMatrix_apply_eq_sMatrix,
    h.2.dualSMatrix_apply_eq_sMatrix_dual_right k i, sMatrix_symm]

variable [IsAlgClosed k] (h : IsModular k θ) (h' : IsModular k φ)
    {a : k} {B : Matrix (SimpleClass C) (SimpleClass E) k}

include h h'

/-- Orthogonality transfers an intertwiner to the Hopf link with
one strand reversed. No compatibility with duals is assumed of `B`. -/
theorem IsModular.dualSMatrix_branching
    (hd : premodularDim k φ = premodularDim k θ / a ^ 2)
    (hS : sMatrix k θ * B = a • (B * sMatrix k φ)) :
    dualSMatrix k θ * B = a • (B * dualSMatrix k φ) := by
  have ha : a ≠ 0 := fun e => (h'.isUnit_premodularDim k).ne_zero (by simp [hd, e])
  have e : sMatrix k θ * (dualSMatrix k θ * B) =
      sMatrix k θ * (a • (B * dualSMatrix k φ)) := by
    rw [← Matrix.mul_assoc, h.sMatrix_mul_dualSMatrix k, Matrix.smul_mul, Matrix.one_mul,
      Matrix.mul_smul, ← Matrix.mul_assoc, hS, Matrix.smul_mul, Matrix.mul_assoc,
      h'.sMatrix_mul_dualSMatrix k, Matrix.mul_smul, Matrix.mul_one, smul_smul,
      smul_smul, ← sq, hd, mul_div_cancel₀ _ (pow_ne_zero 2 ha)]
  simpa only [Matrix.nonsing_inv_mul_cancel_left _ _ (h.isUnit_det_sMatrix k)] using
    congrArg ((sMatrix k θ)⁻¹ * ·) e

/-- Both directions of the normalized branching equations. The transpose
gives the adjoint map when `B` records restriction multiplicities. -/
theorem IsModular.normalized_branching_of_rescaling
    (hd : premodularDim k φ = premodularDim k θ / a ^ 2)
    (hS : sMatrix k θ * B = a • (B * sMatrix k φ))
    (ht : twistMatrix k θ * B = B * twistMatrix k φ) (D ζ : k) :
    let s := D⁻¹ • dualSMatrix k θ
    let t := ζ⁻¹ • twistMatrix k θ
    let s' := (D / a)⁻¹ • dualSMatrix k φ
    let t' := ζ⁻¹ • twistMatrix k φ
    s * B = B * s' ∧ t * B = B * t' ∧ Bᵀ * s = s' * Bᵀ ∧ Bᵀ * t = t' * Bᵀ := by
  intro s t s' t'
  have e : s * B = B * s' := by
    dsimp only [s, s']
    rw [Matrix.smul_mul, Matrix.mul_smul, h.dualSMatrix_branching k h' hd hS,
      smul_smul, inv_div, div_eq_inv_mul]
  have f : t * B = B * t' := by
    dsimp only [t, t']
    rw [Matrix.smul_mul, Matrix.mul_smul, ht]
  refine ⟨e, f, ?_, ?_⟩
  · simpa only [s, s', Matrix.transpose_mul, Matrix.transpose_smul,
      h.1.dualSMatrix_transpose k, h'.1.dualSMatrix_transpose k] using congrArg Matrix.transpose e
  · simpa only [t, t', twistMatrix, Matrix.transpose_mul, Matrix.transpose_smul,
      Matrix.diagonal_transpose] using congrArg Matrix.transpose f

end TensorCategory
end CatLib
