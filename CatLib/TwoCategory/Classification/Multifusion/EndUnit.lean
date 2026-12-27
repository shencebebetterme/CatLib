/-
Copyright 2026 Anthropic PBC. Apache-2.0.
Adapted for CatLib from quantum-topology 4934c65, Lean 4.35.
-/
module
public import CatLib.CategoryTheory.Monoidal.Centralizer.Subcategory
public import CatLib.TwoCategory.Classification.Multifusion
public import CatLib.TwoCategory.UnitEnd
public import CatLib.CategoryTheory.Semisimple.Abelian.FullSubcategory
public import CatLib.TensorCategory.SubcategoryCentralizer

@[expose] public section
open CatLib
/-!
# The endomorphisms of the unit of a multifusion 2-category

They form a multifusion category, and so does its Müger centre.
-/

universe w u

open CategoryTheory CatLib.TensorCategory CatLib.TwoCategory

namespace CatLib.HigherCategory.MultifusionClassification

variable {k : Type w} [Field k] {C : LinearGrayCat.{w, u} k (Fin 1)}

/-- The endomorphisms of the unit of a multifusion 2-category form a multifusion category. -/
theorem isMultifusion_endUnit (hC : C.IsMultifusion) : AdmitsMultifusion k (C.EndUnit 0) :=
  isMultifusion_end (hC.isFiniteSemisimpleTwoCategory.isFiniteSemisimple _ _)
    fun f => hC.isFiniteSemisimpleTwoCategory.adjoints.both f

/-- The Müger centre of the endomorphisms of the unit is multifusion. -/
theorem isMultifusion_mugerCenter (hC : C.IsMultifusion) :
    AdmitsMultifusion k (mugerCenter (C.EndUnit 0)).FullSubcategory := by
  have := isMultifusion_endUnit hC
  obtain ⟨_⟩ := this.rigid
  have := AdmitsLocallyFinite.hasFiniteBiproducts k (C.EndUnit 0)
  exact SemisimpleAbelian.isMultifusion_fullSubcategory k _ ⟨inferInstance⟩

end CatLib.HigherCategory.MultifusionClassification
