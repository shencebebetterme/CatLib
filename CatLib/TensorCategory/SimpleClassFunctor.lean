/-
Copyright 2026 Anthropic PBC. Apache-2.0.
Adapted for CatLib from quantum-topology 4934c65, Lean 4.35.
-/
module

public import CatLib.TensorCategory.SimpleClassDuality
public import CatLib.CategoryTheory.Semisimple.SimpleEmbedding
public import CatLib.CategoryTheory.Monoidal.Duality.MapPairing

/-! # Simple classes and monoidal functors

A monoidal functor preserving simple objects respects the unit and dual
on simple classes. A fully faithful additive functor into a multifusion
category automatically preserves simples by the idempotent criterion.
-/

@[expose] public section
noncomputable section

open CategoryTheory MonoidalCategory
namespace CatLib

variable (k : Type*) [Field k] {C D : Type*} [Category* C] [Category* D]
  [Preadditive C] [Linear k C] [Preadditive D] (F : C ⥤ D)

include k in
/-- Preservation of simples only uses semisimplicity on the target. -/
theorem TensorCategory.simple_map_of_full [AdmitsLocallyFinite k C] [HasSimpleBiproducts D]
    [F.Additive] [F.Full] [F.Faithful] (X : C) [Simple X] : Simple (F.obj X) := by
  let := AdmitsLocallyFinite.toAbelian k C
  exact (HasSimpleBiproducts.decompose _).simple_obj_of_full F

namespace SimpleClass

variable [Linear k D] [MonoidalCategory C] [MonoidalCategory D]

/-- A monoidal functor preserving simples maps the unit class to the unit class. -/
theorem map_unit [AdmitsTensor k C] [AdmitsTensor k D] [F.Monoidal]
    (h : ∀ X, Simple X → Simple (F.obj X)) :
    map F h (unit C k) = unit D k := by
  have := AdmitsTensor.simple_unit k C
  have := AdmitsTensor.simple_unit k D
  have := h (𝟙_ C) inferInstance
  exact (map_of F h (𝟙_ C)).trans (of_eq_iff.mpr ⟨(Functor.Monoidal.εIso F).symm⟩)

/-- This formula is independent of the choices of right duals. -/
theorem map_dual [AdmitsMultitensor k C] [AdmitsMultitensor k D] [F.Monoidal]
    (h : ∀ X, Simple X → Simple (F.obj X)) (i : SimpleClass C) :
    map F h (dual k i) = dual k (map F h i) := by
  obtain ⟨p⟩ := exactPairing_dual k i
  have := h i.rep inferInstance
  have := h (dual k i).rep inferInstance
  let := mapExactPairing F i.rep (dual k i).rep
  exact (dual_of k (F.obj i.rep) (F.obj (dual k i).rep)).symm

section Embedding
omit [MonoidalCategory C]

variable [AdmitsLocallyFinite k C] [AdmitsMultifusion k D] [F.Full] [F.Faithful] [F.Additive]

include k in
theorem simple_obj_of_full (X : C) [Simple X] : Simple (F.obj X) :=
  have := AdmitsMultifusion.toHasSimpleBiproducts k (C := D)
  TensorCategory.simple_map_of_full k F X

/-- The injection on simple classes induced by a fully faithful additive functor. -/
def mapOfFull : SimpleClass C → SimpleClass D :=
  map F (fun X _ => simple_obj_of_full k F X)

/-- Compare the image object and the representative of its class. -/
def repMapOfFullIso (i : SimpleClass C) : (mapOfFull k F i).rep ≅ F.obj i.rep :=
  repMapIso F (fun X _ => simple_obj_of_full k F X) i

theorem mapOfFull_injective : Function.Injective (mapOfFull k F) :=
  map_injective F (fun X _ => simple_obj_of_full k F X)

end Embedding

variable [F.Monoidal] [F.Full] [F.Faithful] [F.Additive]

theorem mapOfFull_unit [AdmitsTensor k C] [AdmitsFusion k D] :
    mapOfFull k F (unit C k) = unit D k :=
  map_unit k F (fun X _ => simple_obj_of_full k F X)

theorem mapOfFull_dual [AdmitsMultitensor k C] [AdmitsMultifusion k D] (i : SimpleClass C) :
    mapOfFull k F (dual k i) = dual k (mapOfFull k F i) :=
  map_dual k F (fun X _ => simple_obj_of_full k F X) i

end SimpleClass
end CatLib
