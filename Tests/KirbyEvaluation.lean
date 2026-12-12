import CatLib.TQFT.KirbyEvaluation

/-! # The empty diagram and the two signed split Kirby components -/

noncomputable section
open CategoryTheory MonoidalCategory CatLib CatLib.TQFT LinkDiagram
open scoped Classical

variable (k : Type*) [Field k] [IsAlgClosed k] {C : Type*} [Category* C]
    [FusionCategory k C] [BraidedCategory C] [Fintype (SimpleClass C)]
    (r : RibbonStructure C) (hm : r.IsModular k) (D : kˣ)
local notation "L" => SimpleClass C
local notation "M" => (0 : Matrix Empty Empty ℤ)
local notation "A" => (fun _ : Empty → L => LinkDiagram.empty (ι := L))
local notation "corr" => RibbonStructure.surgeryCorrection k r hm D

example (i : L) (m : ℤ) :
    weighted k r (unknot () m) (fun _ => Pi.single i 1) =
      FusionCenter.twistScalar k r i ^ m * FusionCenter.ribbonSimpleDimensionOver k r i := by
  rw [weighted, WeightedColors.extend_punit]
  simp [Pi.single_apply, scalar, value_unknot, RibbonStructure.framedUnknot_rep]

omit [IsAlgClosed k] in
theorem kirby_empty_test : kirby k r A = 1 := by
  rw [kirby, WeightedColors.extend_empty, scalar_empty]

example :
    LinkingMatrix.normalized D corr (LinkingMatrix.stabilize M 1)
      (kirby k r (stabilize A 1)) = (D : k)⁻¹ := by
  rw [normalized_positive, kirby_empty_test, LinkingMatrix.normalized_empty]

example (hD : (D : k) ^ 2 = ∑ i : L, FusionCenter.ribbonSimpleDimensionOver k r i ^ 2) :
    LinkingMatrix.normalized D corr (LinkingMatrix.stabilize M (-1))
      (kirby k r (stabilize A (-1))) = (D : k)⁻¹ := by
  rw [normalized_negative k r hm D M A hD, kirby_empty_test, LinkingMatrix.normalized_empty]

#print axioms weighted_single
#print axioms kirby_juxtapose
#print axioms kirby_unknot
#print axioms kirby_stabilize
#print axioms normalized_positive
#print axioms normalized_negative
