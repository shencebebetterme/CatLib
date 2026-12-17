/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-13 16:35:24 +08:00
-/
module

public import CatLib.TensorCategory.Pivotal.TraceIdeal

/-! # Negligible morphisms under duality and tensor product

Bakalov–Kirillov, Lemma 3.3.18. Closing the extra strand reduces each
whiskering to the original trace test. Both mates are then composites
through a whiskering. No scalar field or semisimplicity is required.
-/

@[expose] public section
namespace CatLib
open CategoryTheory CategoryTheory.Limits MonoidalCategory

variable {C : Type*} [Category* C] [MonoidalCategory C] [BraidedCategory C]
  [RigidCategory C] [HasZeroMorphisms C] {r : RibbonStructure C}
  {X Y Z W : C} {f : X ⟶ Y}

namespace NegligibleMorphism

/-- Adding an arbitrary strand on the right preserves negligibility. -/
theorem whiskerRight (hf : NegligibleMorphism r f) (Z : C) : NegligibleMorphism r (f ▷ Z) := by
  intro g
  obtain ⟨h, e⟩ := r.toBraidingTwist.toPivotal.leftTrace_whiskerRight f g
  exact e.trans (hf h)

/-- Sphericity lets us close the extra strand on the left as well. -/
theorem whiskerLeft (hf : NegligibleMorphism r f) (Z : C) : NegligibleMorphism r (Z ◁ f) := by
  intro g
  obtain ⟨h, e⟩ := r.toBraidingTwist.toPivotal.leftTrace_whiskerLeft r.isTraceSpherical f g
  exact e.trans (hf h)

/-- The negligible ideal absorbs tensor products on the right. -/
theorem tensorRight (hf : NegligibleMorphism r f) (g : Z ⟶ W) :
    NegligibleMorphism r (f ⊗ₘ g) := by
  rw [tensorHom_def]
  exact (hf.whiskerRight Z).comp _

/-- The negligible ideal absorbs tensor products on the left. -/
theorem tensorLeft (hf : NegligibleMorphism r f) (g : Z ⟶ W) :
    NegligibleMorphism r (g ⊗ₘ f) := by
  rw [tensorHom_def']
  exact (hf.whiskerLeft Z).comp _

/-- The right mate of a negligible map is negligible. -/
theorem rightMate (hf : NegligibleMorphism r f) : NegligibleMorphism r (fᘁ) := by
  unfold rightAdjointMate
  apply NegligibleMorphism.precomp
  apply NegligibleMorphism.precomp
  exact ((hf.whiskerRight _).whiskerLeft _).comp _

/-- The left mate of a negligible map is negligible. -/
theorem leftMate (hf : NegligibleMorphism r f) : NegligibleMorphism r (ᘁf) := by
  unfold leftAdjointMate
  apply NegligibleMorphism.precomp
  apply NegligibleMorphism.precomp
  exact ((hf.whiskerLeft _).whiskerRight _).comp _

end NegligibleMorphism

namespace NegligibleObject

/-- A direct summand of a negligible object is negligible. -/
theorem of_retract (h : NegligibleObject r Y) (i : X ⟶ Y) (p : Y ⟶ X)
    (e : i ≫ p = 𝟙 X) : NegligibleObject r X := by
  rw [negligibleObject_iff_id, ← e]
  simpa only [Category.comp_id] using (((negligibleObject_iff_id r Y).mp h).precomp i).comp p

/-- Tensoring a negligible object on the right preserves negligibility. -/
theorem tensorRight (h : NegligibleObject r X) (Y : C) : NegligibleObject r (X ⊗ Y) := by
  rw [negligibleObject_iff_id]
  simpa using ((negligibleObject_iff_id r X).mp h).whiskerRight Y

/-- Tensoring a negligible object on the left preserves negligibility. -/
theorem tensorLeft (h : NegligibleObject r X) (Y : C) : NegligibleObject r (Y ⊗ X) := by
  rw [negligibleObject_iff_id]
  simpa using ((negligibleObject_iff_id r X).mp h).whiskerLeft Y

/-- The right dual of a negligible object is negligible. -/
theorem rightDual (h : NegligibleObject r X) : NegligibleObject r (Xᘁ) := by
  rw [negligibleObject_iff_id]
  simpa using ((negligibleObject_iff_id r X).mp h).rightMate

/-- The left dual of a negligible object is negligible. -/
theorem leftDual (h : NegligibleObject r X) : NegligibleObject r (ᘁX) := by
  rw [negligibleObject_iff_id]
  simpa using ((negligibleObject_iff_id r X).mp h).leftMate

end NegligibleObject

section Quotient
variable (k : Type*) [Field k] {A : Type*} [Category* A] [Abelian A] [Linear k A]
  [MonoidalCategory A] [RigidCategory A] [BraidedCategory A] [MonoidalPreadditive A]
  [MonoidalLinear k A] (s : RibbonStructure A)

/-- Exactly the negligible objects become zero under the trace projection.
This test does not require a decomposition into indecomposables. -/
theorem isZero_project_iff_negligible (X : A) :
    IsZero ((s.toBraidingTwist.toPivotal.cyclicTrace k).project.obj X) ↔
      NegligibleObject s X := by
  rw [IsZero.iff_id_eq_zero, ← (s.toBraidingTwist.toPivotal.cyclicTrace k).project.map_id,
    CyclicTrace.map_zero_iff,
    ← negligible_iff_radical, negligibleObject_iff_id]

variable [IsAlgClosed k] [LocallyFinite k A]
include k

/-- For one indecomposable the identity alone detects negligibility. -/
theorem negligibleObject_iff_trace_id {X : A} (h : Indecomposable X) :
    NegligibleObject s X ↔ (s.trace (𝟙 X)).asHom = 0 := by
  rw [← isZero_project_iff_negligible k, CyclicTrace.isZero_project_iff _ h]
  rfl

/-- The abstract dimension criterion underlying BK 3.3.16. An object
decomposed into indecomposables is negligible precisely when every summand
has zero dimension. Cancellation of dimensions is insufficient. -/
theorem negligibleObject_biproduct_iff {I : Type*} [Fintype I] {V : I → A}
    [HasBiproduct V] (h : ∀ i, Indecomposable (V i)) :
    NegligibleObject s (⨁ V) ↔ ∀ i, (s.trace (𝟙 (V i))).asHom = 0 := by
  constructor
  · intro n i
    exact (negligibleObject_iff_trace_id k s (h i)).mp
      (n.of_retract (biproduct.ι V i) (biproduct.π V i) (biproduct.ι_π_self V i))
  · intro e
    rw [negligibleObject_iff_id, negligible_iff_entries k s h h]
    exact fun _ j => Or.inl (e j)

end Quotient
end CatLib
