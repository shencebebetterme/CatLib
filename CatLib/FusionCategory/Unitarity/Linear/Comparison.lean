/-
Copyright 2026 Anthropic PBC. Apache-2.0.
Selected declarations adapted for CatLib from quantum-topology 4934c65, Lean 4.35.
-/
module
public import CatLib.TensorCategory.Semisimple.Criteria
public import CatLib.CategoryTheory.Abelian.SeriesCriteria
public import CatLib.CategoryTheory.Semisimple.Projective
/-
Proper monoidal daggers and unitary modular models.
-/
public import CatLib.TensorCategory.UnitScalar
public import CatLib.FusionCategory.Unitarity.Lifting.CStarOfPositive
public import CatLib.FusionCategory.Unitarity.Spherical
public import CatLib.Modular.MuegerCriterion

@[expose] public section
open CatLib
/-! # Unitary modular categories by sign correction -/

universe v u v' u'

namespace CatLib.TensorCategory

open CategoryTheory MonoidalCategory

/-- The unitary structure given by the dagger of a unitary braided fusion category. -/
theorem IsUnitaryBraidedFusion.isUnitary (C : Type u) [Category.{v} C] [Preadditive C] [Linear ℂ C]
    [MonoidalCategory C] [BraidedCategory C] [AdmitsFusion ℂ C] [DaggerCategory C] [DaggerLinear C]
    [IsUnitaryBraidedFusion C] : CatLib.FusionCategory.IsUnitary C :=
  ⟨{ toDaggerCategory := inferInstance
     toDaggerLinear := inferInstance
     toIsProperDagger := inferInstance
     toUnitaryMonoidalCategory := inferInstance
     dagger_braiding := IsUnitaryBraidedFusion.dagger_braiding }⟩

/-- A braided fusion category with a unitary structure is a unitary braided fusion category, with
the dagger of that structure multiplied by signs. -/
theorem UnitaryStructure.exists_isUnitaryBraidedFusion {C : Type u} [Category.{v} C] [Preadditive C]
    [Linear ℂ C] [MonoidalCategory C] [BraidedCategory C] [AdmitsFusion ℂ C]
    (U : CatLib.FusionCategory.UnitaryStructure C) : ∃ (_ : DaggerCategory C) (_ : DaggerLinear C), IsUnitaryBraidedFusion C := by
  let d := U.toDaggerCategory
  have := U.toDaggerLinear
  have := U.toIsProperDagger
  have := U.toUnitaryMonoidalCategory
  obtain ⟨t, h₁, h₂, h₃⟩ := exists_resign_isPositiveDagger (C := C)
  obtain ⟨hp,hm⟩ := isProperMonoidalDagger_resign t h₁ h₂
  let _ := d.resign t
  have := d.resignLinear t
  exact ⟨d.resign t, d.resignLinear t,
    { CatLib.TensorCategory.isUnitaryFusion_of_isPositiveDagger h₃ with
      dagger_braiding := fun X Y =>
        resign_dagger_braiding (d := d) t h₂ (U.dagger_braiding X Y) }⟩

variable {C : Type u} [Category.{v} C] [Abelian C] [Linear ℂ C] [MonoidalCategory C]
  [MonoidalPreadditive C] [MonoidalLinear ℂ C] [RigidCategory C] [BraidedCategory C]
  [CatLib.FusionCategory.RibbonCategory C] [CatLib.FusionCategory.IsModularCategory ℂ C]

/-- A modular category with a unitary structure is a unitary modular category, with the dagger of
that structure multiplied by signs: its Müger centre is trivial because its S-matrix is
invertible. -/
theorem UnitaryStructure.exists_isUnitaryModular (U : CatLib.FusionCategory.UnitaryStructure C) :
    letI := AdmitsFusion.ofExisting ℂ C
    ∃ (_ : DaggerCategory C) (_ : DaggerLinear C), IsUnitaryModular C := by
  let _ := AdmitsFusion.ofExisting ℂ C
  have := FiniteAbelianCategory.finite_simples (k := ℂ) (C := C)
  obtain ⟨d, dl, h⟩ := UnitaryStructure.exists_isUnitaryBraidedFusion U
  exact ⟨d, dl,
    { h with
      hasTrivialMugerCenter := CatLib.FusionCategory.hasTrivialMuegerCentre_of_isUnit_sMatrix ℂ
        (CatLib.FusionCategory.IsModularCategory.isUnit_sMatrix (k := ℂ) (C := C)) }⟩

end CatLib.TensorCategory
