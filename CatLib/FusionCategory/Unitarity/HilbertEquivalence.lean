/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 08:12:00 +08:00
-/
module

public import CatLib.TensorCategory.Equivalence.PseudoUnitary
public import CatLib.FusionCategory.Unitarity.HilbertPresentation
public import CatLib.FusionCategory.Unitarity.PseudoUnitary

/-! # Unitary representatives of tensor equivalence classes

A graded Hilbert presentation can be transported across an abstract linear
tensor equivalence. In particular the presentation certifies pseudo-unitarity
without a choice of dagger on the category being classified.
-/

@[expose] public section
namespace CatLib
open CategoryTheory GradedHilbert TensorCategory
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 1000000

section
variable {C D : Type*} [Category* C] [Category* D] [Preadditive C] [Preadditive D]
    [Linear ℂ C] [Linear ℂ D] [MonoidalCategory C] [MonoidalCategory D]

theorem TensorCategory.IsTensorEquivalent.unitaryModel (e : IsTensorEquivalent ℂ C D)
    (h : Nonempty (UnitaryModel C)) : Nonempty (UnitaryModel D) := by
  obtain ⟨E,m,a,l⟩ := (isTensorEquivalent_iff ℂ C D).mp e
  exact ⟨h.some.postcompose E⟩

theorem TensorCategory.IsTensorEquivalent.unitaryModel_iff (e : IsTensorEquivalent ℂ C D) :
    Nonempty (UnitaryModel C) ↔ Nonempty (UnitaryModel D) :=
  ⟨e.unitaryModel, e.symm.unitaryModel⟩

end

namespace GradedHilbert.UnitaryModel

/-- A unitary representative in any universe gives a small Hilbert model. -/
theorem of_tensor_equivalence {E C : Type*} [Category* E] [UnitaryFusionCategory E]
    [Category* C] [Preadditive C] [Linear ℂ C] [MonoidalCategory C]
    (e : IsTensorEquivalent ℂ E C) : Nonempty (UnitaryModel C) :=
  e.unitaryModel ⟨ofUnitary E⟩

variable {C : Type*} [Category* C] [FusionCategory ℂ C]

/-- The linear tensor comparison supplied by a graded Hilbert model. -/
theorem tensorEquivalent (U : UnitaryModel C) : IsTensorEquivalent ℂ U.Category C :=
  (isTensorEquivalent_iff ℂ _ _).mpr
    ⟨U.tensorEquivalence,inferInstance,inferInstance,inferInstance⟩

theorem pseudoUnitary (U : UnitaryModel C) : IsPseudoUnitary C :=
  U.tensorEquivalent.pseudoUnitary_iff.mp (CatLib.Unitary.pseudoUnitary _)

/-- To identify the classes admitting unitary models, it suffices to
construct a model for each pseudo-unitary class. -/
theorem iff_of_pseudoUnitary (h : IsPseudoUnitary C → Nonempty (UnitaryModel C)) :
    Nonempty (UnitaryModel C) ↔ IsPseudoUnitary C :=
  ⟨fun U => U.some.pseudoUnitary, h⟩

end GradedHilbert.UnitaryModel

end CatLib
