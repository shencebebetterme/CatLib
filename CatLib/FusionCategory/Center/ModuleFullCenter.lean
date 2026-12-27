/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-27 12:10:30 +08:00
-/
module

public import CatLib.TensorCategory.Module.ActionEnd.FullCenter
public import CatLib.FusionCategory.Center.FullCenterLagrangian
public import CatLib.FusionCategory.IndecomposablePresentation
public import CatLib.TensorCategory.Center.FiniteFullCenter

/-! # Lagrangian full centers of module categories

The full center of a nonzero indecomposable semisimple module category
is Lagrangian. Present the category by a connected separable algebra and
identify the action end with its full center by the universal property.
This gives the same algebra for every such presentation.
See Davydov–Müger–Nikshych–Ostrik, Proposition 4.8.
-/

public section
namespace CatLib.ActionEnd
open CategoryTheory MonoidalCategory FusionCenter
attribute [local instance] centerRigid
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1700000
set_option maxRecDepth 4096
set_option synthInstance.maxSize 4096

universe v
variable (k : Type*) [Field k] [IsAlgClosed k] (C M : Type*) [Category.{v} C] [Category.{v} M]
    [FusionCategory k C] [Abelian M] [Linear k M] [MonoidalLeftAction C M]
    [LinearModuleCategory C M k] [FiniteAbelianCategory k M]

omit [IsAlgClosed k] in
/-- For any algebra presentation of the module category, its action end is
isomorphic to the algebra obtained by the full center construction. -/
theorem algebra_iso_of_presentation (A : Mon C) (T : ModuleEquivalence C M (RightModules A.X))
    (P : FullCenter A.X) : Nonempty ((algebra k C M).toMon ≅ Mon.mk P.obj) := by
  let := RightModules.finiteAbelian k A
  obtain ⟨i⟩ := algebra_iso_of_equivalence k C M (RightModules A.X) T
  obtain ⟨j⟩ := FullCenter.adjointAlgebra_iso k A P
  exact ⟨i ≪≫ j.symm⟩

variable [CharZero k] [Nonempty (SimpleClass M)] (ss : ∀ m : M, IsFiniteSemisimple m)
  (irr : IsIndecomposableSemisimpleAction (C := C) (M := M))
include ss irr

/-- The action end of an indecomposable semisimple module category is Lagrangian. -/
theorem algebra_lagrangian :
    letI := FusionCategory.center k C
    IsLagrangianAlgebra k (algebra k C M).X := by
  let := FusionCategory.center k C
  obtain ⟨A, sep, dim, T, _⟩ :=
    (ModuleInternalHom.indecomposable_iff_connected_presentation k C M).mp ⟨inferInstance, ss, irr⟩
  let P := FullCenter.ofFusion k A.X
  obtain ⟨i⟩ := algebra_iso_of_presentation k C M A T P
  have sem := RightModules.semisimple_of_fusion k sep
  let := RightModules.simple_regular_of_finrank_one k A.X (sem _) dim
  let : Nonempty (SimpleClass (RightModules A.X)) := ⟨SimpleClass.of (RightModules.regular A.X)⟩
  have lag := P.lagrangian k sem (RightModules.indecomposable_of_separable_of_finrank_one k A.X sep dim)
  let e : P.obj ≅ (algebra k C M).X := (Mon.forget _).mapIso i.symm
  let : IsMonHom e.hom := i.inv.isMonHom_hom
  exact lag.of_iso e

variable {k C M} in
/-- Lagrangianity holds for every algebra with the universal property. -/
theorem IsFullCenter.lagrangian {L : Mon (Center C)} (h : IsFullCenter k C M L) :
    letI := FusionCategory.center k C
    IsLagrangianAlgebra k L.X := by
  let := FusionCategory.center k C
  obtain ⟨i⟩ := (isFullCenter_iff k C M L).mp h
  let e : (algebra k C M).X ≅ L.X := (Mon.forget _).mapIso i.symm
  let : IsMonHom e.hom := i.inv.isMonHom_hom
  exact (algebra_lagrangian k C M ss irr).of_iso e

end CatLib.ActionEnd
