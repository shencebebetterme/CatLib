/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-12 03:56:57 +08:00
-/
module

public import CatLib.FusionCategory.Dimension.CategoricalAmbient
import all CatLib.FusionCategory.Dimension.GlobalDimension

/-! # Categorical dimensions of the whole category and the unit subcategory -/

@[expose] public section
noncomputable section
namespace CatLib.ClosedSimpleClasses
open CategoryTheory MonoidalCategory FusionCenter
open scoped Classical
variable {k : Type*} [Field k] [IsAlgClosed k] {C : Type*} [Category* C] [FusionCategory k C]
variable [Fintype (SimpleClass C)]

theorem categoricalDim_trivial : (trivial (C := C) k).categoricalDim = 1 := by
  let W := trivial (C := C) k
  let s := simpleDoubleDualIso (C := C) k
  rw [W.categoricalDim_eq_sum s]
  let u : W.Label := ⟨fusionUnitClass k,rfl⟩
  have eq (x : W.Label) : x = u := Subtype.ext x.property
  rw [Finset.sum_eq_single u]
  · exact unit_norm k _
  · intro x _ hne; exact (hne (eq x)).elim
  · simp

end CatLib.ClosedSimpleClasses
