/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-07 16:48:57 +08:00
-/
module

public import CatLib.FusionCategory.Grothendieck.FusionDuality

/-! # The based ring of a multifusion category -/

@[expose] public section
noncomputable section

open CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory
open scoped Classical
namespace CatLib

variable (k : Type*) [Field k] [IsAlgClosed k] {C : Type*} [Category* C] [Abelian C]
  [Linear k C] [MonoidalCategory C] [RigidCategory C] [MonoidalPreadditive C]
  [IsMultifusionCategory k C] [Fintype (SimpleClass C)]

omit [IsAlgClosed k] [RigidCategory C] [MonoidalPreadditive C] [IsMultifusionCategory k C] in
/-- Every entry in the integral left multiplication matrix of a simple `i`
is a dimension of a Hom space. -/
theorem simpleFusionMatrix_nonneg (i r j : SimpleClass C) : 0 ≤ simpleFusionMatrix k i r j :=
  Int.natCast_nonneg _

/-- A simple summand `i` occurs at most once in the tensor unit of a multifusion
category. Choose a positive entry of its regular matrix. In the expression of the
identity matrix as the sum of the simple matrices weighted by their unit
multiplicities, that entry cannot exceed one. -/
theorem tensorUnitMultiplicity_le_one (i : SimpleClass C) : tensorUnitMultiplicity k i ≤ 1 := by
  have nz := (simpleFusionMatrix_linearIndependent (C := C) k).ne_zero i
  obtain ⟨r, j, hn⟩ : ∃ r j, simpleFusionMatrix k i r j ≠ 0 := by
    by_contra! h
    exact nz (Matrix.ext h)
  have hpos : 1 ≤ simpleFusionMatrix k i r j := by
    have := simpleFusionMatrix_nonneg k i r j
    omega
  have e := congrArg (fun m : Matrix (SimpleClass C) (SimpleClass C) ℤ ↦ m r j)
    (simpleFusionMatrix_sum_unit (C := C) k)
  simp only [Matrix.sum_apply, Matrix.smul_apply] at e
  simp only [zsmul_eq_mul, Int.cast_id] at e
  have bound : (tensorUnitMultiplicity k i : ℤ) * simpleFusionMatrix k i r j ≤ 1 := by
    calc _ ≤ ∑ l, (tensorUnitMultiplicity k l : ℤ) * simpleFusionMatrix k l r j :=
                Finset.single_le_sum (fun l _ ↦ mul_nonneg (Int.natCast_nonneg _)
                  (simpleFusionMatrix_nonneg k l r j)) (Finset.mem_univ i)
         _ = (1 : Matrix (SimpleClass C) (SimpleClass C) ℤ) r j := e
         _ ≤ 1 := by rw [Matrix.one_apply]; split <;> decide
  have : (tensorUnitMultiplicity k i : ℤ) ≤ 1 := by
    have := mul_nonneg (Int.natCast_nonneg (tensorUnitMultiplicity k i)) (sub_nonneg.mpr hpos)
    nlinarith
  exact_mod_cast this

/-- The functional τ of Definition 3.1.3 takes the value one on each
unit summand and zero elsewhere; these values coincide with the multiplicities. -/
theorem multifusion_tau_basis (i : SimpleClass C) :
    (fusionPositiveBasis k).tau (fusionClassBasis k i) = (tensorUnitMultiplicity k i : ℤ) := by
  change (fusionPositiveBasis k).tau ((fusionPositiveBasis k).basis i) = _
  rw [PositiveBasis.tau_basis]
  change (if (fusionClassBasis k).repr 1 i = 0 then 0 else 1) = _
  rw [fusionClassBasis_one_coeff]
  have h := tensorUnitMultiplicity_le_one k i
  rcases Nat.le_one_iff_eq_zero_or_eq_one.mp h with h | h <;> simp [h]

/-- Pairing two simple classes by τ counts the appearances of unit summands
in their tensor product. Transpose duality changes the weighted column sum into
the regular action on the unit, which is a single coordinate vector. -/
theorem multifusion_tau_mul (i j : SimpleClass C) :
    (fusionPositiveBasis k).tau (fusionClassBasis k i * fusionClassBasis k j) =
      if i = fusionDualClass k j then 1 else 0 := by
  have h := fusionUnitEvaluation_simple k (fusionDualClass k i) j
  rw [simpleFusionMatrix_dual] at h
  simp only [fusionUnitEvaluation, LinearMap.sum_apply, LinearMap.smul_apply,
    Matrix.entryLinearMap_apply, Matrix.transpose_apply, zsmul_eq_mul, Int.cast_id] at h
  rw [fusionClassBasis_mul, map_sum]
  simp only [map_smul, multifusion_tau_basis]
  simp only [zsmul_eq_mul, Int.cast_id]
  calc
    _ = ∑ l, (tensorUnitMultiplicity k l : ℤ) * simpleFusionMatrix k i l j :=
      Finset.sum_congr rfl fun l _ ↦ mul_comm _ _
    _ = if j = fusionDualClass k i then 1 else 0 := h
    _ = _ := by
      congr 1
      exact propext ⟨fun h ↦ by rw [h, fusionDualClass_involutive k],
        fun h ↦ by rw [h, fusionDualClass_involutive k]⟩

/-- Proposition 4.9.1 in finite rank. The integral simple-object basis of a
multifusion category has duality induced by rigid duals and the full unit-support
pairing. The tensor unit may have more than one summand. -/
def multifusionBasedRingData : BasedRingData (SimpleClass C) (fusionMatrixAlgebra (C := C) k) where
  toPositiveBasis := fusionPositiveBasis k
  dual := (fusionDualClass_involutive (C := C) k).toPerm _
  dual_involutive := fusionDualClass_involutive k
  anti := fusionRingAnti k
  anti_basis := fusionRingAnti_basis k
  tau_mul := multifusion_tau_mul k

/-- The based ring of a multifusion category has finitely many basis elements. -/
theorem multifusionBasedRingData_isMultifusion :
    (multifusionBasedRingData (C := C) k).IsMultifusion :=
  inferInstanceAs (Finite (SimpleClass C))

end CatLib
