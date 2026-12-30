/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 12:48:03 +08:00
-/
module

public import CatLib.TensorCategory.Unitary.Replacement
public import CatLib.FusionCategory.Unitarity.HilbertPresentation

/-! # Reduction of tensor functor unitarization to fixed universes

The graded Hilbert presentations provide unitary equivalences with
small morphism spaces. Descending a replacement along these comparisons
preserves the original monoidal structure up to the specified isomorphism.
-/

@[expose] public section
namespace CatLib.Unitary
open CategoryTheory GradedHilbert Functor.Monoidal
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.instanceSearchTypes false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1300000
set_option synthInstance.maxSize 4096

/-- For unitarizing complex-linear tensor functors between unitary fusion
categories it suffices to work in object universe one and morphism
universe zero. The source and target may have unrelated universes. -/
theorem tensor_reduction
    (h : ∀ {C D : Type 1} [Category.{0} C] [Category.{0} D] [UFC C] [UFC D]
      (F : C ⥤ D) [F.Monoidal] [F.Additive] [F.Linear ℂ],
      ∃ (G : C ⥤ D) (i : F ≅ G), letI := transport i
        IsUnitary G)
    {C D : Type*} [Category* C] [Category* D] [UFC C] [UFC D]
    (F : C ⥤ D) [F.Monoidal] [F.Additive] [F.Linear ℂ] :
    ∃ (G : C ⥤ D) (i : F ≅ G), letI := transport i
      IsUnitary G := by
  let A := UnitaryModel.ofUnitary C
  let B := UnitaryModel.ofUnitary D
  have a : IsUnitary A.tensorEquivalence.functor := UnitaryModel.ofUnitary_isUnitary C
  have b : IsUnitary B.tensorEquivalence.functor := UnitaryModel.ofUnitary_isUnitary D
  let := B.tensorEquivalence.inverseMonoidal
  have : B.tensorEquivalence.counitIso.hom.IsMonoidal :=
    inferInstanceAs B.tensorEquivalence.counit.IsMonoidal
  apply (a.precomp_iff F).mp
  have t : IsUnitarizable ((A.tensorEquivalence.functor ⋙ F) ⋙ B.tensorEquivalence.inverse) :=
    h _
  exact t.of_postcomp b.isUnitarizable B.tensorEquivalence.counitIso

end CatLib.Unitary
