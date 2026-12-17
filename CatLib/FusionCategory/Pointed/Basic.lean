/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-08 08:24:27 +08:00
-/
module

public import CatLib.TensorCategory.Pointed

/-! # Pointed fusion categories -/

@[expose] public section
noncomputable section

open CategoryTheory CategoryTheory.MonoidalCategory
namespace CatLib

/-- A fusion category is pointed when each simple object is tensor-invertible. -/
@[class] structure PointedFusionCategory (k : Type*) [Field k] (C : Type*) [Category* C]
    extends FusionCategory k C, PointedTensorCategory k C

instance PointedFusionCategory.instFusionCategory {k : Type*} {field : Field k} {C : Type*}
    {cat : Category* C} [s : @PointedFusionCategory k field C cat] :
    @FusionCategory k field C cat := s.toFusionCategory

instance PointedFusionCategory.instPointedTensorCategory {k : Type*} {field : Field k} {C : Type*}
    {cat : Category* C} [s : @PointedFusionCategory k field C cat] :
    @PointedTensorCategory k field C cat := s.toPointedTensorCategory

/-- Equip a fusion category with a proof that all its simples are tensor-invertible. -/
abbrev PointedFusionCategory.ofExisting (k : Type*) [Field k] (C : Type*) [Category* C]
    [FusionCategory k C] (h : IsPointedTensorCategory (C := C)) : PointedFusionCategory k C where
  toFusionCategory := inferInstance
  pointed := h

end CatLib
