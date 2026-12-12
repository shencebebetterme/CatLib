import CatLib.TQFT.SplitSurgery

/-! # The connected sum of two copies of `S¹ × S²`, and opposite blow-ups of `S³` -/

noncomputable section
open CategoryTheory CatLib CatLib.TQFT CatLib.TQFT.LinkDiagram CatLib.FusionCenter
open scoped Classical

variable (k : Type*) [Field k] [IsAlgClosed k] {C : Type*} [Category* C]
    [FusionCategory k C] [BraidedCategory C] [Fintype (SimpleClass C)]
    (r : RibbonStructure C) (hm : r.IsModular k) (D a : kˣ)
    (hD : (D : k) ^ 2 = ∑ i : SimpleClass C, ribbonSimpleDimensionOver k r i ^ 2)

local notation "L" => SimpleClass C
local notation "M" => (fun p : ℤ => Matrix.diagonal (fun _ : Unit => p))
local notation "U" => (fun p : ℤ => fun c : Unit → L => unknot (c ()) p)
local notation "corr" => RibbonStructure.surgeryCorrection k r hm D

include hD in
example :
    surgery k r D a (Matrix.fromBlocks (M 0) 0 0 (M 0)) (juxtapose (U 0) (U 0)) = (D : k) := by
  rw [surgery_split]
  change (D : k) * lens k r D a 0 * lens k r D a 0 = _
  rw [lens_zero k r D a hD, mul_one, mul_one]

include hD in
example :
    surgery k r D corr (Matrix.fromBlocks (M 1) 0 0 (M (-1))) (juxtapose (U 1) (U (-1))) =
      surgery k r D corr (0 : Matrix Empty Empty ℤ) (fun _ => LinkDiagram.empty) := by
  rw [surgery_split, surgery_empty]
  change (D : k) * lens k r D corr 1 * lens k r D corr (-1) = _
  rw [lens_one, lens_neg_one k r D hm hD, mul_inv_cancel₀ D.ne_zero, one_mul]

#print axioms LinkingMatrix.signature_single
#print axioms surgery_split
#print axioms surgery_empty
#print axioms lens_surgeryScalar
#print axioms lens_eq_sum
#print axioms lens_zero
#print axioms lens_one
#print axioms lens_neg_one
#print axioms lens_vacuum_sum
#print axioms translation_neg_pow
#print axioms lens_vacuum
