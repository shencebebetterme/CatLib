/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 13:03:52 +08:00
-/
module

public import CatLib.FusionCategory.Pointed.InvertibleLabels
public import CatLib.FusionCategory.Dimension.NondegenerateCentralizer
public import CatLib.TensorCategory.Crossed.Faithful

/-! # The centralizer of the pointed part and universal degrees

In a nondegenerate braided fusion category the centralizer of the
invertible objects is the neutral component of the universal grading.
The two dimension formulas then determine the order of the grading group.
-/

@[expose] public section
noncomputable section
namespace CatLib
open CategoryTheory MonoidalCategory
open scoped Classical
attribute [local instance] Abelian.hasFiniteBiproducts
set_option backward.isDefEq.respectTransparency false

variable (k : Type*) [Field k] [IsAlgClosed k] {C : Type*} [Category* C]
    [BraidedFusionCategory k C] [Fintype (SimpleClass C)]
local notation "P" => ClosedSimpleClasses.invertibles k C
local notation "γ" => fusionUniversalGrading k C

namespace ClosedSimpleClasses

/-- Centralization against the pointed part tests membership in the adjoint
subcategory on all objects. -/
theorem centralizer_invertibles_property (nd : IsMugerNondegenerate C) :
    (P).centralizer.property = adjointSubcategory (⊤ : ObjectProperty C) := by
  rw [centralizer,centralizerClasses_property,invertibles_property,
    (adjoint_pointed_centralizers (k := k) nd).2]

/-- The same equality on the lattice of fusion subcategories. -/
theorem centralizer_invertibles (nd : IsMugerNondegenerate C) :
    (P).centralizer = (γ).neutralClasses := by
  have e : (P).centralizer.property = (γ).neutralClasses.property := by
    rw [centralizer_invertibles_property k nd,← fusionUniversalGrading_neutral k C]
    rfl
  exact le_antisymm ((property_le_iff ..).mp e.le) ((property_le_iff ..).mp e.ge)

end ClosedSimpleClasses

/-- The universal grading group and the group of invertibles have the
same order in every characteristic. -/
theorem card_universalGradingGroup_eq_card_units (nd : IsMugerNondegenerate C) :
    Nat.card (fusionUniversalGradingGroup k C) = Nat.card (Skeleton C)ˣ := by
  let := fusionUniversalGradingGroup_finite k C
  let := Fintype.ofFinite (fusionUniversalGradingGroup k C)
  have dim := (P).fpDim_mul_centralizer_of_ambient_nondegenerate nd
  rw [ClosedSimpleClasses.centralizer_invertibles k nd,
    (γ).faithful_iff_fpDim.mp (fusionUniversalGrading_faithful k C),
    ClosedSimpleClasses.fpDim_invertibles k] at dim
  have c := mul_right_cancel₀ (γ).neutralClasses.fpDim_pos.ne' dim
  rw [Nat.card_eq_fintype_card]
  exact_mod_cast c.symm

end CatLib
