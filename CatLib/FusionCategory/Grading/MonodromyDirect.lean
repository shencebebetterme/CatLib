module

public import CatLib.FusionCategory.Grading.MonodromyGrading
public import CatLib.FusionCategory.GradedComponents

/-! # When the scalar-monodromy sum is direct

EGNO 8.22.1(iii) allows a zero fixed object. Then the scalar sectors
all contain the unit. The fusion subcategory still exists, but the
specified sectors cannot be the components of a grading.
-/

@[expose] public section
noncomputable section
namespace CatLib
open CategoryTheory Limits MonoidalCategory
open scoped Classical
set_option backward.isDefEq.respectTransparency false

variable {k : Type*} [Field k] [IsAlgClosed k] {C : Type*} [Category* C]
    [BraidedFusionCategory k C] [Fintype (SimpleClass C)]
local notation "S" X => scalarMonodromyClasses (k := k) X

/-- The specified components form a grading exactly for nonzero X. -/
theorem exists_scalarMonodromyGrading_iff (X : C) :
    letI := (S X).fusionCategory
    letI := Fintype.ofEquiv {i // (S X).mem i} (S X).simpleEquiv.symm
    (∃ γ : FusionGrading k (S X).Category kˣ,
      ∀ r Y, γ.component k _ r Y ↔ ScalarMonodromy r X Y.obj) ↔ ¬ IsZero X := by
  let := (S X).fusionCategory
  let := Fintype.ofEquiv {i // (S X).mem i} (S X).simpleEquiv.symm
  constructor
  · rintro ⟨γ, spec⟩ hx
    let i := fusionUnitClass (C := (S X).Category) k
    obtain ⟨x, hx'⟩ := Infinite.exists_notMem_finset ({0, ↑(γ.degree i)} : Finset k)
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hx'
    let r := Units.mk0 x hx'.1
    have he : γ.degree i = r := (γ.component_simple_rep r i).mp
      ((spec r i.rep).mpr (ScalarMonodromy.of_isZero_left r hx _))
    exact hx'.2 (congrArg Units.val he.symm)
  · exact fun hx => ⟨scalarMonodromyGrading X hx, scalarMonodromyGrading_component X hx⟩

end CatLib
