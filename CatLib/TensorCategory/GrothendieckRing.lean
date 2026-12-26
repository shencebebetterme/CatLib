/-
Copyright 2026 Anthropic PBC. Apache-2.0.
Adapted for CatLib from quantum-topology 4934c65, Lean 4.35.
-/
module

public import CatLib.TensorCategory.Semisimple.GrothendieckRing
public import CatLib.TensorCategory.Semisimple.Criteria
public import CatLib.TensorCategory.SimpleClassInvolution
public import CatLib.TensorCategory.HomFinrank
public import CatLib.TensorCategory.HomSymm
public import CatLib.TensorCategory.TensorExact

/-! # Duality and multiplicities in the simple basis

The ring and its basis are the universal Grothendieck ring and the
composition basis. The formulas below use the same duality on simple
classes for all choices of dual objects.
-/

@[expose] public section
namespace CatLib

open CategoryTheory CategoryTheory.Limits MonoidalCategory
open FusionCategory

variable (k : Type*) [Field k] {C : Type*} [Category* C] [Abelian C]
  [Linear k C] [MonoidalCategory C] [MonoidalPreadditive C] [RigidCategory C]
  [IsMultifusionCategory k C]

attribute [local instance] AdmitsMultifusion.ofExisting

theorem SimpleClass.dual_eq_comm (s t : SimpleClass C) :
    dual k s = t ↔ dual k t = s := by
  constructor <;> rintro rfl <;> simp [dual_dual]

variable [IsAlgClosed k]

theorem IsMultifusionCategory.multiplicity_eq_finrank_hom (X : C) (s : SimpleClass C) :
    LocallyFinite.multiplicity k X s = Module.finrank k (s.rep ⟶ X) :=
  (IsMultifusionCategory.semisimple (k := k) X).multiplicity_eq_finrank_hom k s

namespace GrothendieckRing

omit [IsAlgClosed k] in
theorem finrank_hom_comm (X Y : C) :
    Module.finrank k (X ⟶ Y) = Module.finrank k (Y ⟶ X) := by
  have := IsMultifusionCategory.schur k (C := C)
  exact TensorCategory.finrank_hom_comm_of_isSemisimple X Y

open scoped Classical in
theorem finrank_hom_unit_rep_tensor_rep (s t : SimpleClass C) :
    Module.finrank k (𝟙_ C ⟶ s.rep ⊗ t.rep) = if SimpleClass.dual k s = t then 1 else 0 := by
  have := simple_rightDual_of_simple k s.rep
  rw [HomFinrank.finrank_hom_unit_tensor s.rep (s.repᘁ) t.rep, finrank_hom_simple_simple]
  exact if_congr (SimpleClass.dual_eq_iff k s t).symm rfl rfl

open IsMultifusionCategory in
theorem multiplicity_of_exactPairing (X X' : C) [ExactPairing X X'] (s : SimpleClass C) :
    LocallyFinite.multiplicity k X' s = LocallyFinite.multiplicity k X (SimpleClass.dual k s) := by
  obtain ⟨a⟩ := (SimpleClass.dual_eq_iff k _ _).mp (SimpleClass.dual_dual k s)
  rw [multiplicity_eq_finrank_hom, HomFinrank.finrank_hom_congr a.symm (Iso.refl X'),
    HomFinrank.finrank_hom_dual X X' (SimpleClass.dual k s).rep ((SimpleClass.dual k s).repᘁ),
    finrank_hom_comm, multiplicity_eq_finrank_hom]

end GrothendieckRing
end CatLib
