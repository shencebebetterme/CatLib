import CatLib.TQFT.FramingSurgery
import CatLib.TQFT.FramingProjector

/-! # Framed link evaluations and the two signed stabilization factors -/

noncomputable section
open CategoryTheory MonoidalCategory CatLib FusionCenter ModularFunctor
open scoped Classical

section General

variable {C : Type*} [Category* C] [MonoidalCategory C] [BraidedCategory C] [RigidCategory C]
    (r : RibbonStructure C) (X Y : C)

example : r.framedUnknot X (-1) = r.trace (r.θ.inv.app X) := by
  simp [RibbonStructure.framedUnknot]

example (m : ℤ) : r.framedUnknot (Xᘁ : C) m = r.framedUnknot X m :=
  r.framedUnknot_dual X m

example : r.positiveHopf X Y = r.trace ((β_ Y X).hom ≫ (β_ X Y).hom) :=
  r.positiveHopf_comm X Y

end General

section Fusion

variable (k : Type*) [Field k] [IsAlgClosed k] {C : Type*} [Category* C]
    [BraidedFusionCategory k C] [Fintype (SimpleClass C)] (r : RibbonStructure C)
    (hm : r.IsModular k) (i j : SimpleClass C)
    (D : kˣ) (hD : (D : k) ^ 2 = ∑ l : SimpleClass C, ribbonSimpleDimensionOver k r l ^ 2)

example (m : ℤ) :
    (TensorCategory.unitEndEquiv (k := k) (C := C)).symm (r.framedUnknot i.rep m) =
      twistScalar k r i ^ m * ribbonTrace k r i.rep (𝟙 i.rep) :=
  r.framedUnknot_rep k i m

example : (TensorCategory.unitEndEquiv (k := k) (C := C)).symm
    (r.trace ((β_ i.rep j.rep).hom ≫ (β_ j.rep i.rep).hom)) = r.sMatrix k i j :=
  r.positiveHopf_rep k i j

example : (TensorCategory.unitEndEquiv (k := k) (C := C)).symm
    (r.positiveHopf (i.repᘁ : C) j.rep) = hopfLinkMatrix k r i j :=
  r.positiveHopf_dual_left k i j

include hm in
example {X : C} (f : i.rep ⟶ X) (h : i ≠ fusionUnitClass k) :
    f ≫ ((∑ l : SimpleClass C, ribbonSimpleDimensionOver k r l ^ 2)⁻¹ •
      (r.weightedLoop k (ribbonSimpleDimensionOver k r)).app X) = 0 := by
  rw [r.comp_normalized_kirbyLoop k hm i f, ite_eq_right h]

local notation "a" => RibbonStructure.surgeryCorrection k r hm D

example (n : ℕ) (σ : ℤ) (v : k) :
    surgeryScalar D a (n+1) (σ+1) (v * r.kirbyUnknot k 1) = surgeryScalar D a n σ v :=
  r.surgeryScalar_stabilize_positive k hm D n σ v

include hD in
example (n : ℕ) (σ : ℤ) (v : k) :
    surgeryScalar D a (n+1) (σ-1) (v * r.kirbyUnknot k (-1)) = surgeryScalar D a n σ v :=
  r.surgeryScalar_stabilize_negative k hm D hD n σ v

include hD in
example : surgeryScalar D a 1 0 (r.kirbyUnknot k 0) = 1 :=
  r.surgeryScalar_zero_framed k D hD a

include hD in
example : surgeryScalar D a 1 1 (r.kirbyUnknot k 1) =
    surgeryScalar D a 1 (-1) (r.kirbyUnknot k (-1)) := by
  have pos := r.surgeryScalar_stabilize_positive k hm D 0 0 1
  have neg := r.surgeryScalar_stabilize_negative k hm D hD 0 0 1
  simpa using pos.trans neg.symm

end Fusion

open CatLib.RibbonStructure
#print axioms framing_add
#print axioms framing_mate
#print axioms framing_app_of_scalar
#print axioms framedUnknot_closure
#print axioms framedUnknot_dual
#print axioms framedUnknot_simple
#print axioms framedUnknot_sum
#print axioms positiveHopf_comm
#print axioms positiveHopf_simple
#print axioms positiveHopf_dual_left
#print axioms positiveHopf_move_dual
#print axioms kirbyColor_fusion
#print axioms weightedLoop_rep
#print axioms weightedLoop_dual_row
#print axioms weightedLoop_kirby
#print axioms comp_normalized_kirbyLoop
#print axioms normalized_kirbyLoop_idempotent
#print axioms kirbyUnknot_eq_sum
#print axioms kirbyUnknot_mul
#print axioms surgeryCorrection_sq
#print axioms surgeryScalar_zero_framed
#print axioms surgeryScalar_stabilize_positive
#print axioms surgeryScalar_stabilize_negative
