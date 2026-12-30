/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-27 14:15:10 +08:00
-/
module

public import CatLib.CategoryTheory.Semisimple.SimpleTransformations
public import CatLib.TensorCategory.Pivotal.Cover.Preserving
public import CatLib.TensorCategory.Pivotal.ScalarTrace
public import CatLib.TensorCategory.Pivotal.SimpleDimension
public import CatLib.TensorCategory.UnitScalar

/-!
# Detecting pivotal functors by dimensions

For a fully faithful linear tensor functor out of a semisimple tensor category,
the double-dual comparison preserves the pivot if and only if simple
dimensions are preserved.
-/

@[expose] public section
noncomputable section
namespace CatLib
open CategoryTheory MonoidalCategory FusionCenter
open Functor.LaxMonoidal Functor.OplaxMonoidal
set_option backward.isDefEq.respectTransparency false

variable (k : Type*) [Field k]

section
variable {C : Type*} [Category* C] [TensorCategory k C] (p : PivotalStructure C)

/-- The scalar dimension acts on the tensor unit as the pivotal dimension. -/
theorem PivotalStructure.asHom_dim (X : C) :
    (p.dim X).asHom = p.scalarDim k X • 𝟙 _ := by
  rw [PivotalStructure.scalarDim, ← TensorCategory.endScalar_eq_unitEndEquiv, HasScalarEnd.smul_id]

variable {D : Type*} [Category* D] [TensorCategory k D] (q : PivotalStructure D)
    (F : C ⥤ D) [F.Monoidal] [F.Linear k]

/-- Pivotal linear functors preserve scalar dimensions. -/
theorem FusionCenter.PivotalPair.Preserves.scalarDim
    (h : PivotalPair.Preserves F p q) (X : C) :
    q.scalarDim k (F.obj X) = p.scalarDim k X := by
  apply (hasScalarEnd_unit k (C := D)).smul_id_injective
  have e := h.leftTrace (𝟙 X)
  rw [F.map_id, PivotalStructure.leftTrace_id, PivotalStructure.leftTrace_id,
    q.asHom_dim k, p.asHom_dim k, Functor.map_smul, F.map_id,
    Linear.smul_comp, Category.id_comp, Linear.comp_smul, Functor.Monoidal.ε_η] at e
  exact e

end

variable [IsAlgClosed k] {C D : Type*} [Category* C] [Category* D]
    [TensorCategory k C] [SemisimpleMultitensorCategory k C] [TensorCategory k D] (p : PivotalStructure C) (q : PivotalStructure D)

/-- Two pivot components on a simple object are equal if their traces agree. -/
theorem PivotalStructure.simple_component_eq (r : PivotalStructure C) (X : C) [Simple X]
    (h : p.scalarDim k X = r.scalarDim k X) : p.iso.hom.app X = r.iso.hom.app X := by
  let := LocallyFinite.hom_finite (k := k) X X
  obtain ⟨a, e⟩ := exists_smul_id_eq (TensorCategory.bijective_algebraMap_end_of_simple k X)
    (p.iso.hom.app X ≫ r.iso.inv.app X)
  have f : a • r.iso.hom.app X = p.iso.hom.app X := by
    simpa only [Linear.smul_comp, Category.id_comp, Category.assoc, Iso.inv_hom_id_app,
      Category.comp_id] using congrArg (· ≫ r.iso.hom.app X) e
  have t := (TensorCategory.unitEndEquiv (k := k) (C := C)).symm.injective h
  have eq := congrArg End.asHom t
  change (leftQuantumTrace (p.iso.hom.app X)).asHom =
    (leftQuantumTrace (r.iso.hom.app X)).asHom at eq
  have nz : (leftQuantumTrace (r.iso.hom.app X)).asHom ≠ 0 := fun hz =>
    leftQuantumTrace_ne_zero_of_semisimple k (X := X)
      (SemisimpleMultitensorCategory.semisimple (k := k)) (r.iso.app X) (End.ext hz)
  rw [← f] at eq
  have ha : a = 1 := by
    apply smul_left_injective k nz
    simpa [leftQuantumTrace, Linear.smul_comp, Linear.comp_smul] using eq
  simpa only [ha, one_smul] using f.symm

/-- Dimensions of simples determine the pivot throughout the category. -/
theorem PivotalStructure.component_eq_of_scalarDim (r : PivotalStructure C)
    (h : ∀ X : C, Simple X → p.scalarDim k X = r.scalarDim k X) (X : C) :
    p.iso.hom.app X = r.iso.hom.app X := by
  apply Semisimple.map_ext_simple (𝟭 C) (SemisimpleMultitensorCategory.semisimple (k := k) X)
  intro i a
  rw [p.iso.hom.naturality, r.iso.hom.naturality,
    p.simple_component_eq k r i.rep (h i.rep inferInstance)]

variable (F : C ⥤ D) [F.Monoidal] [F.Linear k]

/-- A full tensor embedding preserves pivots exactly when simple dimensions agree. -/
theorem FusionCenter.PivotalPair.preserves_iff_scalarDim [F.Full] [F.Faithful] :
    PivotalPair.Preserves F p q ↔
      ∀ X : C, Simple X → q.scalarDim k (F.obj X) = p.scalarDim k X := by
  refine ⟨fun h X _ => h.scalarDim k p q F X, fun h X => ?_⟩
  have e : PivotalPair.Preserves F (q.restrict F) q := q.restrict_component F
  rw [p.component_eq_of_scalarDim k (q.restrict F)
    (fun Y hs => (h Y hs).symm.trans (e.scalarDim k _ _ _ Y))]
  exact e X

end CatLib
