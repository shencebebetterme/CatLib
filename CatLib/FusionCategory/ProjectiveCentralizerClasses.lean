/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-12 03:49:43 +08:00
-/
module

public import CatLib.FusionCategory.ProjectiveCentralizer

/-! # The projective centralizer of an arbitrary collection of objects -/

@[expose] public section
noncomputable section
namespace CatLib
open CategoryTheory Limits MonoidalCategory
open scoped Classical
set_option backward.isDefEq.respectTransparency false
variable {k : Type*} [Field k] [IsAlgClosed k] {C : Type*} [Category* C] [BraidedFusionCategory k C]

/-- The fusion subcategory of objects projectively centralizing a given collection.
This tests the monodromy separately for every pair of simple constituents. -/
def projectiveCentralizerClasses (P : ObjectProperty C) : ClosedSimpleClasses k C :=
  ClosedSimpleClasses.ofTensorClosed k
    (fun i => ∀ Y, P Y → ∀ (B : C) [Simple B] (j : B ⟶ Y), Mono j → HasScalarDoubleBraiding k B i.rep)
    (by
      intro Y _ B _ _ _
      let f := (fusionUnitClassRepIso (C := C) k).hom
      let : IsIso (B ◁ f) := inferInstanceAs (IsIso ((tensorLeft B).map f))
      exact ⟨1, (ScalarMonodromy.unit_right (k := k) B).of_mono_right f⟩)
    (by
      intro i j l hi hj n Y hY B _ f hf
      obtain ⟨r,hr⟩ := hi Y hY B f hf
      obtain ⟨s,hs⟩ := hj Y hY B f hf
      obtain ⟨u,hu⟩ := Module.finrank_pos_iff_exists_ne_zero.mp (Nat.pos_of_ne_zero n)
      let := mono_of_nonzero_from_simple hu
      let := (tensorLeftAdjunction B (Bᘁ : C)).isRightAdjoint
      let : Mono (B ◁ u) := (tensorLeft B).map_mono u
      exact ⟨r*s, ScalarMonodromy.of_mono_right (ScalarMonodromy.tensor_right hr hs) u⟩)

/-- The label construction realizes the objectwise projective centralizer of EGNO 8.22.4. -/
theorem projectiveCentralizerClasses_property (P : ObjectProperty C) :
    (projectiveCentralizerClasses (k := k) P).property = projectiveCentralizer k P := by
  funext X
  apply propext
  constructor
  · intro h Y hY A B _ _ f g hf hg
    let e := SimpleClass.repOfIso A
    have occurs : e.hom ≫ f ≠ 0 := fun zero =>
      id_nonzero A (by
        have z : f = 0 := (cancel_epi e.hom).mp (by simpa using zero)
        apply (cancel_mono f).mp
        simp [z])
    obtain ⟨r,hr⟩ := h (SimpleClass.of A) ⟨_,occurs⟩ Y hY B g hg
    let : IsIso (B ◁ e.inv) := inferInstanceAs (IsIso ((tensorLeft B).map e.inv))
    exact ⟨r, (ScalarMonodromy.of_mono_right hr e.inv).symm⟩
  · intro h i ⟨f,hf⟩ Y hY B _ g hg
    let := mono_of_nonzero_from_simple hf
    obtain ⟨r,hr⟩ := h Y hY i.rep B f g inferInstance hg
    exact ⟨r, (ScalarMonodromy.symm hr : ScalarMonodromy r B i.rep)⟩

end CatLib

