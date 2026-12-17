/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-08 08:56:22 +08:00
-/
module

public import CatLib.TensorCategory.Basic
public import CatLib.CategoryTheory.Monoidal.InvertibleObjects

/-! # Pointed tensor categories -/

@[expose] public section

open CategoryTheory
namespace CatLib

/-- A tensor category in which every simple object has a two-sided tensor inverse. -/
@[class] structure PointedTensorCategory (k : Type*) [Field k] (C : Type*) [Category* C]
    extends TensorCategory k C where
  /-- Tensor-invertibility in the specified monoidal category. -/
  pointed : IsPointedTensorCategory (C := C)

instance PointedTensorCategory.instTensorCategory {k : Type*} {field : Field k} {C : Type*}
    {cat : Category* C} [s : @PointedTensorCategory k field C cat] :
    @TensorCategory k field C cat := s.toTensorCategory

/-- Equip a tensor category with a proof of tensor-invertibility of its simples. -/
abbrev PointedTensorCategory.ofExisting (k : Type*) [Field k] (C : Type*) [Category* C]
    [TensorCategory k C] (h : IsPointedTensorCategory (C := C)) : PointedTensorCategory k C where
  toTensorCategory := inferInstance
  pointed := h

end CatLib
