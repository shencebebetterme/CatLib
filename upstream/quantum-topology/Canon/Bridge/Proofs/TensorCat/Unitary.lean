/-
Copyright 2026 Anthropic PBC. Apache-2.0.
Selected declarations adapted for CatLib from quantum-topology 4934c65, Lean 4.35.
-/
module
/-
Unitary modular models across the two parts of the library.
-/
public import Canon.Bridge.Proofs.TensorCat.Fusion
public import Canon.Lemmas.TensorCat.Unitarise.CStarOfPositive
public import Canon.Other.Proofs.Category.Unitary
public import Canon.Other.Proofs.Lemmas.Category.Modular.MuegerCriterion

@[expose] public section
/-! # Unitary modular categories in the two parts of the library -/

universe v u v' u'

namespace TensorCat

open CategoryTheory MonoidalCategory

section Structure

variable {C : Type u} [Category.{v} C] [Preadditive C] [Linear ℂ C] [MonoidalCategory C]

/-- The dagger of a unitary structure, as a conjugate-linear involution of the morphisms. -/
@[reducible]
def DaggerCategory.ofOther (U : Canon.MonoidalUnitaryStructure C) : DaggerCategory C where
  dagger :=
    { toFun := U.dagger
      map_add' := U.dagger_add
      map_smul' := U.dagger_smul }
  dagger_comp := U.dagger_comp
  dagger_dagger := U.dagger_dagger

end Structure

section Existence

/-- The unitary structure given by the dagger of a unitary braided fusion category. -/
theorem isUnitary_other (C : Type u) [Category.{v} C] [Preadditive C] [Linear ℂ C]
    [MonoidalCategory C] [BraidedCategory C] [IsFusion ℂ C] [DaggerCategory C]
    [IsUnitaryBraidedFusion C] : Canon.IsUnitary C :=
  ⟨{ dagger := fun f => DaggerCategory.dagger f
     dagger_comp := DaggerCategory.dagger_comp
     dagger_dagger := DaggerCategory.dagger_dagger
     dagger_add := fun f g => map_add DaggerCategory.dagger f g
     dagger_smul := fun z f => map_smulₛₗ DaggerCategory.dagger z f
     eq_zero_of_dagger_comp_self := fun f h =>
       IsUnitaryFusion.eq_zero_of_dagger_comp_self f h
     dagger_tensorHom := IsUnitaryFusion.dagger_tensorHom
     dagger_associator := IsUnitaryFusion.dagger_associator
     dagger_leftUnitor := IsUnitaryFusion.dagger_leftUnitor
     dagger_rightUnitor := IsUnitaryFusion.dagger_rightUnitor
     dagger_braiding := IsUnitaryBraidedFusion.dagger_braiding }⟩

end Existence

/-- A braided fusion category with a unitary structure is a unitary braided fusion category, with
the dagger of that structure multiplied by signs. -/
theorem exists_isUnitaryBraidedFusion_of_other {C : Type u} [Category.{v} C] [Preadditive C]
    [Linear ℂ C] [MonoidalCategory C] [BraidedCategory C] [IsFusion ℂ C]
    (U : Canon.UnitaryStructure C) : ∃ _ : DaggerCategory C, IsUnitaryBraidedFusion C := by
  let d := DaggerCategory.ofOther U.toMonoidalUnitaryStructure
  have : FurtherNotions.IsProperMonoidalDagger C :=
    { eq_zero_of_dagger_comp_self := U.eq_zero_of_dagger_comp_self
      dagger_tensorHom := U.dagger_tensorHom
      dagger_associator := U.dagger_associator
      dagger_leftUnitor := U.dagger_leftUnitor
      dagger_rightUnitor := U.dagger_rightUnitor }
  obtain ⟨t, h₁, h₂, h₃⟩ := exists_resign_isPositiveDagger (C := C)
  have := FurtherNotions.isProperMonoidalDagger_resign t h₁ h₂
  let _ := d.resign t
  exact ⟨inferInstance,
    { FurtherNotions.isUnitaryFusion_of_isPositiveDagger h₃ with
      dagger_braiding := fun X Y =>
        FurtherNotions.resign_dagger_braiding (d := d) t h₂ (U.dagger_braiding X Y) }⟩

variable {C : Type u} [Category.{v} C] [Abelian C] [Linear ℂ C] [MonoidalCategory C]
  [MonoidalPreadditive C] [MonoidalLinear ℂ C] [RigidCategory C] [BraidedCategory C]
  [Canon.RibbonCategory C] [Canon.IsModularCategory ℂ C]

/-- A modular category with a unitary structure is a unitary modular category, with the dagger of
that structure multiplied by signs: its Müger centre is trivial because its S-matrix is
invertible. -/
theorem exists_isUnitaryModular_of_other (U : Canon.UnitaryStructure C) :
    letI := IsFusion.of_otherFusionCategory ℂ C
    ∃ _ : DaggerCategory C, IsUnitaryModular C := by
  let _ := IsFusion.of_otherFusionCategory ℂ C
  have := Canon.IsMultifusionCategory.finite_simpleClass (k := ℂ) (C := C)
  obtain ⟨_, h⟩ := exists_isUnitaryBraidedFusion_of_other U
  exact ⟨inferInstance,
    { h with
      hasTrivialMugerCenter := Canon.hasTrivialMuegerCentre_of_isUnit_sMatrix ℂ
        (Canon.IsModularCategory.isUnit_sMatrix (k := ℂ) (C := C)) }⟩

end TensorCat
