/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-08 08:24:27 +08:00
-/
module

public import CatLib.TensorCategory.Braided.Fusion

/-! # Symmetric fusion categories -/

@[expose] public section
noncomputable section

open CategoryTheory CategoryTheory.MonoidalCategory
namespace CatLib

/-- A fusion category with a symmetric braiding on its chosen tensor product. -/
@[class] structure SymmetricFusionCategory (k : Type*) [Field k] (C : Type*) [Category* C]
    extends BraidedFusionCategory k C where
  /-- Braiding twice acts identically on each tensor product. -/
  symmetry (X Y : C) : (β_ X Y).hom ≫ (β_ Y X).hom = 𝟙 (X ⊗ Y)

instance SymmetricFusionCategory.instBraidedFusionCategory {k : Type*} {field : Field k} {C : Type*}
    {cat : Category* C} [s : @SymmetricFusionCategory k field C cat] :
    @BraidedFusionCategory k field C cat := s.toBraidedFusionCategory

/-- Use the same braiding to obtain Mathlib's symmetric monoidal structure. -/
@[instance_reducible]
instance (priority := 100) SymmetricFusionCategory.symmetric (k : Type*) [Field k]
    (C : Type*) [Category* C] [S : SymmetricFusionCategory k C] : SymmetricCategory C where
  toBraidedCategory := S.braided
  symmetry := S.symmetry

/-- Equip an existing fusion category with its given Mathlib symmetric braiding. -/
abbrev SymmetricFusionCategory.ofExisting (k : Type*) [Field k] (C : Type*)
    [Category* C] [FusionCategory k C] [SymmetricCategory C] : SymmetricFusionCategory k C where
  toFusionCategory := inferInstance
  braided := inferInstance
  symmetry := SymmetricCategory.symmetry

end CatLib
