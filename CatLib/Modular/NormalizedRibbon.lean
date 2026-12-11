module

public import CatLib.Modular.VerlindeOver
public import CatLib.Modular.MugerCriterion

/-! # Normalizing the ribbon S-matrix (EGNO §§8.19–20)

For a ribbon structure both traces give the same dimension, and the
multiplicity-space trace in (8.70) is the ordinary tensor multiplicity.
These calculations treat this specialization of the mixed-trace formulas.
-/

@[expose] public section
noncomputable section
namespace CatLib.FusionCenter
open CategoryTheory Matrix
open scoped Classical

variable (k : Type*) [Field k] [IsAlgClosed k] {C : Type*} [Category* C]
  [FusionCategory k C] [BraidedCategory C] (r : RibbonStructure C)
local notation "L" => SimpleClass C
local notation "d" => ribbonSimpleDimensionOver k r
local notation "S" => r.sMatrix k

/-- The normalized Hopf link of two simples in a ribbon category. -/
def normalizedRibbonMatrix : Matrix L L k :=
  Matrix.of fun i j => S i j / (d i * d j)

local notation "H" => normalizedRibbonMatrix k r

/-- Centralizing pairs have normalized Hopf link one. -/
theorem normalizedRibbonMatrix_of_centralizes (i j : L) (h : Centralizes i.rep j.rep) :
    H i j = 1 := by
  change S i j / (d i * d j) = 1
  rw [r.sMatrix_of_centralizes k i j h]
  have nz := mul_ne_zero (ribbonDimension_ne_zero_over k r i) (ribbonDimension_ne_zero_over k r j)
  simpa only [ribbonSimpleDimensionOver, ribbonTrace_id_eq_pivotalDimension] using div_self nz

variable [ft : Fintype (SimpleClass C)]

/-- The normalized structure constants in (8.70) include the dimension of
the output in the numerator and the two input dimensions in the denominator. -/
theorem normalizedRibbonMatrix_product (a i j : L) :
    H a i * H a j = ∑ l : L,
      (fusionMultiplicity k i.rep j.rep l.rep : k) * d l / (d i * d j) * H a l := by
  simp only [normalizedRibbonMatrix, of_apply, div_mul_div_comm, sMatrix_product_over,
    Finset.sum_div]
  refine Finset.sum_congr rfl fun l _ => ?_
  have ha : d a ≠ 0 := ribbonDimension_ne_zero_over k r a
  have hi : d i ≠ 0 := ribbonDimension_ne_zero_over k r i
  have hj : d j ≠ 0 := ribbonDimension_ne_zero_over k r j
  have hl : d l ≠ 0 := ribbonDimension_ne_zero_over k r l
  field_simp

/-- Scaling both axes by invertible diagonal matrices preserves nonsingularity. -/
theorem normalizedRibbonMatrix_isUnit_iff : IsUnit H ↔ r.IsModular k := by
  let A := diagonal (fun i : L => (d i)⁻¹)
  have e : H = A * S * A := by
    ext i j
    rw [mul_diagonal, diagonal_mul]
    simp only [normalizedRibbonMatrix, of_apply, div_eq_mul_inv, _root_.mul_inv_rev]
    ring
  have nz : A.det ≠ 0 := by
    rw [det_diagonal]
    exact Finset.prod_ne_zero_iff.mpr fun i _ =>
      inv_ne_zero (ribbonDimension_ne_zero_over k r i)
  rw [e, Matrix.isUnit_iff_isUnit_det, isUnit_iff_ne_zero, det_mul, det_mul,
    mul_ne_zero_iff, mul_ne_zero_iff, and_iff_right nz, and_iff_left nz]
  let := FiniteAbelianCategory.finite_simples (k := k) (C := C)
  cases Subsingleton.elim ft (Fintype.ofFinite L)
  rfl

end CatLib.FusionCenter

namespace CatLib.FusionCenter
open CategoryTheory
open scoped Classical
attribute [local instance] Abelian.hasFiniteBiproducts

/-- The normalized ribbon matrix detects the triviality of the Müger center
in characteristic zero. -/
theorem normalizedRibbonMatrix_isUnit_iff_muger (k : Type*) [Field k] [IsAlgClosed k]
    [CharZero k] {C : Type*} [Category* C] [BraidedFusionCategory k C]
    [Fintype (SimpleClass C)] (r : RibbonStructure C) :
    IsUnit (normalizedRibbonMatrix k r) ↔ IsMugerNondegenerate C :=
  (normalizedRibbonMatrix_isUnit_iff k r).trans (r.isModular_iff_isMugerNondegenerate_over k)

end CatLib.FusionCenter
