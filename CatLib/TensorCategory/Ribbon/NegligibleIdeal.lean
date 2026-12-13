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
end CatLib
