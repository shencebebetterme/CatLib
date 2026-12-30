/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 13:45:59 +08:00
-/
module

public import CatLib.TwoCategory.EquivalenceReflection
public import CatLib.TwoCategory.Modules.Unitary.Biequivalence
public import CatLib.TwoCategory.Unitary.Pointwise

/-! # Detecting unitary module equivalences by ordinary functors

For a unitary module functor, equivalence of ordinary categories is the
only remaining condition for a unitary adjoint equivalence. In a diagram
the same pointwise criterion applies when naturality squares are unitary.
The inverse still consists of dagger functors with unitary lineators.
-/

@[expose] public section
noncomputable section
namespace CatLib.TwoCategory
open CategoryTheory Bicategory Pseudofunctor MonoidalCategory
open scoped Pseudofunctor.StrongTrans
universe v u w t
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1500000
set_option synthInstance.maxSize 4096

/-- Equivalence of an ordinary module 1-cell is detected by the
underlying functor of abelian categories. -/
theorem ModCat.isEquivalence_iff {k : Type w} [Field k] {C : Type t} [Category.{v} C]
    [Abelian C] [Linear k C] [MonoidalCategory C] {M N : ModCat.{v,u} k C}
    (F : M ⟶ N) : Bicategory.IsEquivalence F ↔ F.obj.toFunctor.IsEquivalence := by
  constructor
  · rintro ⟨G,⟨i⟩,⟨j⟩⟩
    let E : Bicategory.Equivalence M N := .mkOfAdjointifyCounit i j
    exact (ModCat.toModuleEquivalence E).isEquivalence
  · intro h
    let E : ModuleEquivalence C M N := { F.obj with isEquivalence := h }
    exact (ModCat.ofModuleEquivalence (M := M) (N := N) E).isEquivalence

namespace UnitaryModCat
variable {C : Type t} [Category.{v} C] [UFC C]
  {M N : UnitaryModCat.{v,u} C}

/-- A unitary module functor is a bicategorical equivalence exactly
when its underlying plain functor is an equivalence of categories. -/
theorem isEquivalence_iff (F : M ⟶ N) :
    Bicategory.IsEquivalence F ↔ F.obj.toFunctor.IsEquivalence :=
  (isEquivalence_map_iff (forget C).toPseudofunctor
    (fun _ _ => inferInstance) (f := F)).symm.trans (ModCat.isEquivalence_iff (down F))

/-- Both unit and counit can be chosen unitary without replacing the
given forward functor. -/
theorem unitary_equivalence_iff (F : M ⟶ N) :
    F.obj.toFunctor.IsEquivalence ↔
    ∃ E : Bicategory.Equivalence M N, E.hom = F ∧
      IsUnitaryIso E.unit ∧ IsUnitaryIso E.counit := by
  rw [← isEquivalence_iff]
  constructor
  · rintro ⟨G,⟨i⟩,⟨j⟩⟩
    let E : Bicategory.Equivalence M N := .mkOfAdjointifyCounit i j
    exact ⟨CStarBicategory.normalize E,rfl,
      CStarBicategory.normalize_unit E,CStarBicategory.normalize_counit E⟩
  · rintro ⟨E,rfl,_⟩
    exact E.isEquivalence

variable {J : Type*} [Bicategory J] {L R : J ⥤ᵖ UnitaryModCat.{v,u} C}

/-- For a transformation of diagrams with unitary squares one checks
ordinary equivalence of categories separately at each vertex. -/
theorem pointwise_iff {η : L ⟶ R} (u : unitaryNaturality L R η) :
    (∀ j, (η.app j).obj.toFunctor.IsEquivalence) ↔
    ∃ E : Bicategory.Equivalence L R, E.hom = η ∧
      UnitaryTransformation.IsUnitaryEquivalence E :=
  (forall_congr' fun j => (isEquivalence_iff (η.app j)).symm).trans
    (UnitaryTransformation.pointwise_iff u)

end UnitaryModCat
end CatLib.TwoCategory
