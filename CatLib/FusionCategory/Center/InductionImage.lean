/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-18 02:20:40 +08:00
-/
module

public import CatLib.FusionCategory.Center.AlgebraDescent
public import CatLib.FusionCategory.Center.CanonicalPreservation
public import CatLib.TensorCategory.Center.FiniteBraidedLift

/-! # Image of the induction map on tensor autoequivalences -/

@[expose] public section
noncomputable section
namespace CatLib.FusionCenter
open CategoryTheory MonoidalCategory
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1100000

variable {k : Type*} [Field k] [IsAlgClosed k] {B C : Type*} [Category* B] [Category* C]
  [FusionCategory k B] [FusionCategory k C]
  (E : LinearBraidedEquivalence k (Center B) (Center C))
attribute [local instance] centerRigid

/-- Preservation of the canonical algebra characterizes induced braided
equivalences of centers, in every characteristic. -/
theorem induction_image :
    Nonempty (transportedAlgebra E ≅ canonicalAlgebra k C) ↔
    ∃ (P : B ⥤ C) (_ : P.Monoidal) (_ : P.IsEquivalence) (_ : P.Additive) (_ : P.Linear k),
      E.Isomorphic (linearMapEquivalence P) :=
  CentralEnd.induction_image (FusionCategory.centralInductionAdjunction k B) E
    (FusionCategory.centralInductionAdjunction k C)

theorem induced_of_algebra (i : transportedAlgebra E ≅ canonicalAlgebra k C) :
    ∃ (P : B ⥤ C) (_ : P.Monoidal) (_ : P.IsEquivalence) (_ : P.Additive) (_ : P.Linear k),
      E.Isomorphic (linearMapEquivalence P) := (induction_image E).mp ⟨i⟩

end CatLib.FusionCenter
