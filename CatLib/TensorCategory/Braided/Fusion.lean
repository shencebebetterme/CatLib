/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-08 08:21:45 +08:00
-/
module

public import CatLib.TensorCategory.Basic
public import Mathlib.CategoryTheory.Monoidal.Braided.Basic

/-! # Braided fusion categories -/

@[expose] public section
open CategoryTheory
namespace CatLib

/-- A fusion category with a chosen braiding on its tensor product. -/
@[class] structure BraidedFusionCategory (k : Type*) [Field k] (C : Type*) [Category* C]
    extends FusionCategory k C where
  /-- The chosen braiding of the underlying fusion category. -/
  [braided : BraidedCategory C]

@[instance_reducible] instance (priority := 100) BraidedFusionCategory.instBraided
    {k : Type*} {field : Field k} {C : Type*} {cat : Category* C}
    [s : @BraidedFusionCategory k field C cat] : @BraidedCategory C cat s.monoidal := s.braided

instance BraidedFusionCategory.instFusionCategory {k : Type*} {field : Field k} {C : Type*}
    {cat : Category* C} [s : @BraidedFusionCategory k field C cat] :
    @FusionCategory k field C cat := s.toFusionCategory

/-- Use a braiding already given on the chosen tensor product. -/
abbrev BraidedFusionCategory.ofExisting (k : Type*) [Field k] (C : Type*) [Category* C]
    [FusionCategory k C] [BraidedCategory C] : BraidedFusionCategory k C where
  toFusionCategory := inferInstance

end CatLib
