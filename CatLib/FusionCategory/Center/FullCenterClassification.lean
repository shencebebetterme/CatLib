/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-27 12:12:11 +08:00
-/
module

public import CatLib.FusionCategory.Center.ModuleFullCenter
public import CatLib.FusionCategory.Finiteness.MoritaClasses
public import CatLib.FusionCategory.Center.UnderlyingEtaleModules
public import CatLib.FusionCategory.Witt.ComponentPresentation
public import CatLib.FusionCategory.CondensableOrder

/-! # Full centers classify indecomposable semisimple module categories

Davydov–Müger–Nikshych–Ostrik, *The Witt group of non-degenerate braided
fusion categories*, Proposition 4.8. Reconstruction only needs the underlying
algebra of the full center. For surjectivity, restrict the given Lagrangian
algebra to a simple orbit of modules over its underlying algebra.
-/

@[expose] public section
noncomputable section
namespace CatLib
open CategoryTheory MonoidalCategory MonoidalLeftAction Limits FusionCenter
open scoped CategoryTheory.Obj
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1800000
set_option synthInstance.maxSize 4096
set_option maxRecDepth 4600
universe u v w w'

section Exact
variable {k : Type*} [Field k] [IsAlgClosed k]
    {C M N : Type*} [Category.{v} C] [FiniteTensorCategory k C]
    [Category.{v} M] [Abelian M] [Linear k M] [MonoidalLeftAction C M]
    [LinearModuleCategory C M k] [FiniteAbelianCategory k M]
    [Category.{v} N] [Abelian N] [Linear k N] [MonoidalLeftAction C N]
    [LinearModuleCategory C N k] [FiniteAbelianCategory k N] [Nonempty (SimpleClass N)]
    {L R : Mon (Center C)}

/-- Two exact indecomposable modules have isomorphic full centers precisely
when they are equivalent. The choices of representing algebras are arbitrary. -/
theorem ActionEnd.IsFullCenter.iso_iff (p : ActionEnd.IsFullCenter k C M L)
    (q : ActionEnd.IsFullCenter k C N R) (ex : IsExactModuleAction C M)
    (ey : IsExactModuleAction C N) (hx : IsIndecomposableModuleCategory k C M)
    (hy : IsIndecomposableModuleCategory k C N) :
    Nonempty (L ≅ R) ↔ Nonempty (ModuleEquivalence C M N) := by
  obtain ⟨i⟩ := (ActionEnd.isFullCenter_iff k C M L).mp p
  obtain ⟨j⟩ := (ActionEnd.isFullCenter_iff k C N R).mp q
  constructor
  · rintro ⟨e⟩
    exact ActionEnd.reconstruct ex ey hx hy
      ((Center.forget C).mapMon.mapIso (i.symm ≪≫ e ≪≫ j))
  · rintro ⟨T⟩
    obtain ⟨e⟩ := ActionEnd.algebra_iso_of_equivalence k C M N T
    exact ⟨i ≪≫ e ≪≫ j.symm⟩
end Exact

variable {k : Type v} [Field k] [IsAlgClosed k] [CharZero k]
    {C : Type u} [Category.{v} C] [FusionCategory k C]
attribute [local instance] centerRigid FusionCategory.center

namespace SemisimpleModuleModel

variable (M : SemisimpleModuleModel.{w} k C)

omit [IsAlgClosed k] [CharZero k] in
private theorem exactAction : IsExactModuleAction C M.carrier :=
  fun _ _ _ => projective_of_semisimple M.semisimple _

/-- A nonzero indecomposable semisimple module is automatically finite. -/
theorem finiteAbelian : FiniteAbelianCategory k M.carrier :=
  M.comparison.finiteAbelian_of_finiteTensor M.exactAction

attribute [local instance] finiteAbelian nonzero

/-- The full center criterion with no choice of algebra presenting either module. -/
theorem fullCenter_iso_iff (N : SemisimpleModuleModel.{w'} k C)
    {L R : Mon (Center C)} (p : ActionEnd.IsFullCenter k C M.carrier L)
    (q : ActionEnd.IsFullCenter k C N.carrier R) :
    Nonempty (L ≅ R) ↔ Nonempty (ModuleEquivalence C M.carrier N.carrier) :=
  p.iso_iff q M.exactAction N.exactAction
    (M.comparison.indecomposable_of_finiteTensor M.exactAction)
    (N.comparison.indecomposable_of_finiteTensor N.exactAction)

/-- Every Lagrangian algebra represents the full center of an indecomposable
module category. The module category can be taken in the universe of right modules. -/
theorem exists_fullCenter (L : Mon (Center C)) (h : IsLagrangianAlgebra k L.X) :
    ∃ M : SemisimpleModuleModel.{max u v} k C, ActionEnd.IsFullCenter k C M.carrier L := by
  let := h.1.1.1
  let : FiniteAbelianCategory k (RightModules ((Center.forget C).obj L.X)) :=
    RightModules.finiteAbelian k ((Center.forget C).mapMon.obj L)
  obtain ⟨ss,⟨s⟩⟩ := h.underlying_modules
  obtain ⟨B,F,full,faithful,nz,sem,irr,_⟩ :=
    simpleActionOrbit.exists_algebraEmbedding (C := C) k ss s
  let P := FullCenter.ofFusion k B.X
  let i := h.restrictIso P (P.lagrangian k sem irr) F.toFunctor
  obtain ⟨j⟩ := FullCenter.adjointAlgebra_iso k B P
  let X : SemisimpleModuleModel.{max u v} k C := ⟨RightModules B.X, sem, nz, irr⟩
  let := RightModules.finiteAbelian k B
  exact ⟨X, (ActionEnd.isFullCenter_iff k C (RightModules B.X) L).mpr ⟨i ≪≫ j⟩⟩

local notation "Lagrangians" => {A : CondensableAlgebraClass k (Center C) //
    CondensableAlgebraClass.fpDim A ^ 2 = fusionGlobalFPDim (C := Center C) k}

/-- The class of the full center in the embedding poset of connected étale algebras. -/
def fullCenterClass : Lagrangians :=
  let h := ActionEnd.algebra_lagrangian k C M.carrier M.semisimple M.indecomposable
  ⟨CondensableAlgebraClass.of h.1, h.2⟩

/-- The class of a given Lagrangian algebra is the image of a module exactly
when that algebra satisfies the universal property for the module. -/
theorem fullCenterClass_eq_iff_isFullCenter (L : Mon (Center C)) (h : IsLagrangianAlgebra k L.X) :
    M.fullCenterClass = ⟨CondensableAlgebraClass.of h.1, h.2⟩ ↔
      ActionEnd.IsFullCenter k C M.carrier L := by
  rw [Subtype.ext_iff, eq_comm, ActionEnd.isFullCenter_iff]
  exact CondensableAlgebraClass.of_eq_of_iff h.1
    (ActionEnd.algebra_lagrangian k C M.carrier M.semisimple M.indecomposable).1

theorem fullCenterClass_eq_iff (N : SemisimpleModuleModel.{w'} k C) :
    M.fullCenterClass = N.fullCenterClass ↔ Nonempty (ModuleEquivalence C M.carrier N.carrier) := by
  rw [eq_comm]
  exact (N.fullCenterClass_eq_iff_isFullCenter (ActionEnd.algebra k C M.carrier).toMon
    (ActionEnd.algebra_lagrangian k C M.carrier M.semisimple M.indecomposable)).trans
    ((ActionEnd.isFullCenter_iff k C N.carrier _).trans
      (M.fullCenter_iso_iff N (ActionEnd.isFullCenter_algebra k C M.carrier)
        (ActionEnd.isFullCenter_algebra k C N.carrier)))

variable (k C) in
/-- DMNO, Proposition 4.8. Taking the full center gives a bijection from
module equivalence classes to algebra isomorphism classes of Lagrangian
algebras in the Drinfeld center. -/
def fullCenterEquiv :
    Quotient (moduleSetoid.{max u v} k C) ≃ Lagrangians := by
  refine Equiv.ofBijective (Quotient.lift fullCenterClass
    (fun M N e => (M.fullCenterClass_eq_iff N).mpr e)) ⟨?_, ?_⟩
  · intro x y
    refine Quotient.inductionOn₂ x y ?_
    exact fun M N h => Quotient.sound ((M.fullCenterClass_eq_iff N).mp h)
  · rintro ⟨A,hA⟩
    induction A using Quotient.inductionOn with
    | _ L =>
      have lag : IsLagrangianAlgebra k L.obj.X := ⟨L.property, hA⟩
      obtain ⟨M,p⟩ := exists_fullCenter L.obj lag
      exact ⟨Quotient.mk _ M, (M.fullCenterClass_eq_iff_isFullCenter L.obj lag).mpr p⟩

end SemisimpleModuleModel
end CatLib
