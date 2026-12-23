/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-23 15:45:03 +08:00
-/
module

public import CatLib.FusionCategory.SubcategoryProjector

/-! # The support projector commutes with right tensoring -/

@[expose] public section
noncomputable section
open CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory CatLib.FusionCenter
open scoped Classical
namespace CatLib
variable {k : Type*} [Field k] [IsAlgClosed k] {C : Type*} [Category* C] [FusionCategory k C]
set_option backward.isDefEq.respectTransparency false

namespace ClosedSimpleClasses
variable (S : ClosedSimpleClasses k C) [Fintype (SimpleClass C)]

/-- Right tensoring by a supported object preserves both the supported and the
complementary simple summands. -/
theorem supportProjector_tensor_right {U : C} (hU : S.property U) (X : C) :
    (simpleSupportProjector k S.mem).app (X ⊗ U) = (simpleSupportProjector k S.mem).app X ▷ U := by
  let p := simpleSupportProjector k S.mem
  have hrep (i : SimpleClass C) : p.app (i.rep ⊗ U) = p.app i.rep ▷ U := by
    by_cases hi : S.mem i
    · rw [(S.supportProjector_eq_id_iff _).mpr (ObjectProperty.prop_tensor ((S.simple_rep i).mpr hi) hU),
        (S.supportProjector_eq_id_iff _).mpr ((S.simple_rep i).mpr hi)]
      exact (id_whiskerRight i.rep U).symm
    · have zero : p.app (i.rep ⊗ U) = 0 := by
        apply hom_ext_from_simple k
        intro j f
        rw [comp_simpleSupportProjector S.mem (X := i.rep ⊗ U) j f, comp_zero]
        split
        next hj =>
          by_contra nz
          let e := tensorRightHomLinearEquiv k j.rep (ᘁU : C) U i.rep
          have ne : e.symm f ≠ 0 := fun eq => nz (e.symm.map_eq_zero_iff.mp eq)
          let := epi_of_nonzero_to_simple ne
          exact hi ((S.simple_rep i).mp (S.property.prop_of_epi (e.symm f)
            (ObjectProperty.prop_tensor ((S.simple_rep j).mpr hj) (S.leftDual_mem hU))))
        next => rfl
      rw [zero, simpleSupportProjector_rep, ite_eq_right hi, MonoidalPreadditive.zero_whiskerRight]
  apply map_ext_simple k (tensorRight U)
  intro i f
  change f ▷ U ≫ p.app (X ⊗ U) = f ▷ U ≫ p.app X ▷ U
  have nat := p.naturality (f ▷ U)
  change f ▷ U ≫ _ = p.app (i.rep ⊗ U) ≫ f ▷ U at nat
  rw [nat, hrep, ← comp_whiskerRight, ← comp_whiskerRight]
  exact congrArg (· ▷ U) (p.naturality f).symm

end ClosedSimpleClasses
end CatLib
