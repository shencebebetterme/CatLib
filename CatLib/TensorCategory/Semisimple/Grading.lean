/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-11 18:42:17 +08:00
-/
module

public import CatLib.TensorCategory.Semisimple.GrothendieckRing
public import CatLib.FusionRing.Grading.Neutral

/-! # Universal grading in arbitrary semisimple rank

EGNO §4.14, with the correction to the opening sentence. The grading
relations on simple objects are the nonzero structure constants of the
Grothendieck ring. Neither the set of simple objects nor the grading group
is required to be finite.
-/

@[expose] public section
noncomputable section
namespace CatLib
open CategoryTheory MonoidalCategory GrothendieckRing
variable (k : Type*) [Field k] (C : Type*) [Category* C] [Abelian C] [Linear k C]
  [MonoidalCategory C] [RigidCategory C] [MonoidalPreadditive C] [IsTensorCategory k C]

/-- Grading the simple objects by their tensor product rules. -/
abbrev SemisimpleGrading (G : Type*) [Group G] :=
  (compositionPositiveBasis (C := C) k).Grading G

/-- The universal group of the relations on the simple basis of Gr(C). -/
abbrev semisimpleUniversalGradingGroup :=
  (compositionPositiveBasis (C := C) k).UniversalGradingGroup

/-- The universal degree assignment sends each simple to the corresponding generator. -/
def semisimpleUniversalGrading : SemisimpleGrading k C (semisimpleUniversalGradingGroup k C) :=
  (compositionPositiveBasis (C := C) k).universalGrading

/-- The universal property from §3.6 on the actual simple basis. -/
theorem semisimpleUniversalGrading_lift {G : Type*} [Group G] (d : SemisimpleGrading k C G) :
    ∃! f : semisimpleUniversalGradingGroup k C →* G, ∀ i,
      f ((semisimpleUniversalGrading k C).degree i) = d.degree i :=
  ⟨d.lift _, d.lift_degree _, d.lift_unique _⟩

variable {C} [IsAlgClosed k] (ss : ∀ X : C, IsFiniteSemisimple X)
include ss

/-- A nonzero structure constant means precisely that the simple labelled l
occurs as a subobject of the indicated tensor product. -/
theorem GrothendieckRing.composition_coeff_ne_zero_iff (i j l : SimpleClass C) :
    (compositionPositiveBasis (C := C) k).coeff i j l ≠ 0 ↔
      ∃ f : l.rep ⟶ i.rep ⊗ j.rep, f ≠ 0 := by
  change coordinates k (compositionBasis k i * compositionBasis k j) l ≠ 0 ↔ _
  rw [compositionBasis_apply, compositionBasis_apply, ← of_tensor, coordinates_hom k ss]
  constructor
  · intro hn
    by_contra! h
    have : Subsingleton (l.rep ⟶ i.rep ⊗ j.rep) := ⟨fun a b => (h a).trans (h b).symm⟩
    simp [Module.finrank_zero_of_subsingleton] at hn
  · rintro ⟨f, hf⟩
    have : Nontrivial (l.rep ⟶ i.rep ⊗ j.rep) := nontrivial_of_ne _ _ hf
    exact_mod_cast (Module.finrank_pos (R := k) (M := (l.rep ⟶ i.rep ⊗ j.rep))).ne'

/-- EGNO 4.14.4. Every element of the universal group occurs as a degree. -/
theorem semisimpleUniversalGrading_faithful :
    Function.Surjective (semisimpleUniversalGrading k C).degree :=
  (semisimpleBasedRingData k ss).universalGrading_faithful
    (semisimpleBasedRingData_isUnital k ss)

end CatLib
