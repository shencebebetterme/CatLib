/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-11 15:31:43 +08:00
-/
import CatLib.FusionCategory.Dimension.TotalPositivity
import CatLib.FusionCategory.Sphericalization.CanonicalCover
import CatLib.FusionCategory.Sphericalization.BalancedComparison

/-! # The canonical fourth dual, the spherical cover, and positivity (EGNO §7) -/

open CategoryTheory CatLib CatLib.FusionCenter

section
variable {k C : Type*} [Field k] [IsAlgClosed k] [Category* C] [FusionCategory k C]

example : FourthDualTensorCompatible (canonicalFourthDual (C := C) k) :=
  canonicalFourthDual_tensor k

example {X : C} (f : (doubleDual C).obj X ⟶ X) :
    leftQuantumTrace (rightAdjointMate f) =
      leftQuantumTrace (f ≫ (canonicalFourthDual k).hom.app X) :=
  canonicalFourthDual_trace_mate k f

attribute [local instance] CanonicalCover.monoidal CanonicalCover.rigid

example : ∃ p : PivotalStructure (CanonicalCover.Cover k C), p.IsSpherical :=
  ⟨CanonicalCover.pivotal k, CanonicalCover.pivotal_isSpherical k⟩

example [CharZero k] [Fintype (SimpleClass C)] (i : SimpleClass C) :
    IsTotallyPositiveAlgebraic (squaredNormOfIso k (simpleDoubleDualIso k i)) :=
  (squaredNormOfIso_totallyPositive k (simpleDoubleDualIso k) i).1
end

-- The previously chosen complex comparison produces this same fourth dual.
example {C : Type*} [Category* C] [FusionCategory ℂ C] [Fintype (SimpleClass C)] :
    canonicalFourthDual (C := C) ℂ = SphericalCover.fourthSquare BalancedCover.comparison :=
  canonicalFourthDual_eq_square ℂ _ fun i => BalancedCover.balanced_simple i.rep

#print axioms CatLib.FusionCenter.canonicalFourthDual_eq_square
#print axioms CatLib.FusionCenter.canonicalFourthDual_app_iff
#print axioms CatLib.FusionCenter.canonicalFourthDual_trace_mate
#print axioms CatLib.FusionCenter.CanonicalCover.pivotal_isSpherical
#print axioms CatLib.FusionCenter.squaredNormOfIso_totallyPositive
#print axioms CatLib.FusionCenter.categoricalDimOfIso_sub_one_totallyNonnegative
