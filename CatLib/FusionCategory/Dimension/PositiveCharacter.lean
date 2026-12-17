/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-07 16:55:11 +08:00
-/
module

public import CatLib.FusionRing.Table.PositiveCharacter
public import CatLib.FusionCategory.Center.DimensionQuotient
public import CatLib.FusionCategory.Grothendieck.TableCharacter

/-! # A positive Grothendieck character and dimension divisibility

The positive character of the numbered fusion table lifts to a ring map
`GrothendieckRing C →+* ℝ`. For spherical categories this supplies the
positive character in the global dimension quotient theorem.
-/

@[expose] public section
noncomputable section
namespace CatLib

open CategoryTheory CatLib FusionCenter

variable {C : Type*} [Category* C] [Abelian C] [Linear ℂ C] [MonoidalCategory C]
    [RigidCategory C] [MonoidalPreadditive C] [IsFusionCategory ℂ C] [Fintype (SimpleClass C)]

/-- Every complex fusion category admits the positive dimension character
on its actual Grothendieck ring. -/
theorem exists_positive_grothendieck_character :
    ∃ χ : GrothendieckRing C →+* ℝ, ∀ i : SimpleClass C, 0 < χ (GrothendieckRing.of i.rep) := by
  let e := (Fintype.equivFin (SimpleClass C)).symm
  have hd := (categoryTable_laws ℂ e).fpDim_dimensionCharacter
  obtain ⟨χ, hχ⟩ := ModularDimension.exists_character e _ hd
  exact ⟨χ, fun i => by obtain ⟨j, rfl⟩ := e.surjective i; rw [hχ]; exact hd.positive j⟩

/-- ENO's global dimension quotient is integral for every spherical complex
fusion category, in any rank. -/
theorem spherical_global_dimension_quotient (p : PivotalStructure C) (hs : p.IsSpherical) :
    IsIntegral ℤ ((∑ i : SimpleClass C, pivotalDimension ℂ p i.rep ^ 2) / (fusionGlobalFPDim (C := C) ℂ : ℂ)) := by
  obtain ⟨χ, hχ⟩ := exists_positive_grothendieck_character (C := C)
  exact spherical_dimension_quotient_isIntegral p hs χ hχ

end CatLib
