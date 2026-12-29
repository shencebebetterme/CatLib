/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-29 12:14:55 +08:00
-/
module

public import CatLib.Classification.Invariant
public import CatLib.Models.SlTwo.ModuleClassification
public import CatLib.FusionCategory.Center.FullCenterClassification

/-! # Module equivalence classes of SU(2) and their ADE ranks

The quotient is CatLib's existing quotient of indecomposable nonzero
semisimple module models by module equivalence. It suffices to take
object universe one and small Hom spaces because all labels occur on
right modules over connected separable algebras. The class map also
accepts categories with objects and morphisms in arbitrary universes.
-/

@[expose] public section
noncomputable section
namespace CatLib.SlTwo.SU2
open CategoryTheory MonoidalCategory SemisimpleModuleModel
open scoped MonoidalLeftAction
attribute [local instance] SemisimpleModuleModel.nonzero SemisimpleModuleModel.finiteAbelian
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1200000
variable {k : ℕ}

/-- The module model represented by a connected separable algebra. -/
def rightModuleModel (A : Mon (SU2 k)) (sep : IsSeparableAlgebraObject A.X)
    (dim : Module.finrank ℂ (𝟙_ (SU2 k) ⟶ A.X) = 1) :
    SemisimpleModuleModel.{1} ℂ (SU2 k) := by
  let := RightModules.linearModuleCategory ℂ A.X
  let ss := RightModules.semisimple_of_fusion ℂ sep
  let := RightModules.simple_regular_of_finrank_one ℂ A.X (ss _) dim
  exact ⟨RightModules A.X,ss,⟨SimpleClass.of (RightModules.regular A.X)⟩,
    RightModules.indecomposable_of_separable_of_finrank_one ℂ A.X sep dim⟩

/-- The quotient has a representative for every allowed rank and two
models represent the same class precisely when their ranks agree. -/
theorem module_classifiedBy_rank (hk : 1 ≤ k) :
    ClassifiedBy (moduleSetoid.{1} ℂ (SU2 k))
      (fun M => Nat.card (SimpleClass M.carrier)) (IsModuleRank k) where
  exists_iff r := by
    constructor
    · intro h
      obtain ⟨A,sep,dim,w⟩ := (module_rank_iff hk r).mp h
      exact ⟨rightModuleModel A sep dim,w⟩
    · rintro ⟨M,rfl⟩
      exact module_rank hk M.semisimple M.indecomposable
  equiv_iff M N :=
    module_equiv_iff_rank hk M.semisimple M.indecomposable N.semisimple N.indecomposable

variable (hk : 1 ≤ k)

/-- The intrinsic ADE label at fixed positive level. -/
def moduleClassesEquiv :
    Quotient (moduleSetoid.{1} ℂ (SU2 k)) ≃ {r // IsModuleRank k r} :=
  (module_classifiedBy_rank hk).classesEquiv

@[simp] theorem moduleClassesEquiv_mk (M : SemisimpleModuleModel.{1} ℂ (SU2 k)) :
    (moduleClassesEquiv hk (Quotient.mk _ M)).val = Nat.card (SimpleClass M.carrier) := rfl

variable {M : Type*} [Category* M] [Abelian M] [Linear ℂ M] [MonoidalLeftAction (SU2 k) M]
    [LinearModuleCategory (SU2 k) M ℂ] [FiniteAbelianCategory ℂ M] [Nonempty (SimpleClass M)]
    (ss : ∀ m : M, IsFiniteSemisimple m)
    (irr : IsIndecomposableSemisimpleAction (C:=SU2 k) (M:=M))

/-- The class of an action in arbitrary object and Hom universes. -/
def moduleClassOf : Quotient (moduleSetoid.{1} ℂ (SU2 k)) :=
  (moduleClassesEquiv hk).symm ⟨_,module_rank hk ss irr⟩

@[simp] theorem moduleClassesEquiv_classOf :
    (moduleClassesEquiv hk (moduleClassOf hk ss irr)).val = Nat.card (SimpleClass M) :=
  congrArg Subtype.val ((moduleClassesEquiv hk).apply_symm_apply _)

theorem moduleClassOf_eq_mk_iff (N : SemisimpleModuleModel.{1} ℂ (SU2 k)) :
    moduleClassOf hk ss irr = Quotient.mk _ N ↔
      Nonempty (ModuleEquivalence (SU2 k) M N.carrier) := by
  rw [← (moduleClassesEquiv hk).injective.eq_iff, Subtype.ext_iff,
    moduleClassesEquiv_classOf, moduleClassesEquiv_mk]
  exact (module_equiv_iff_rank hk ss irr N.semisimple N.indecomposable).symm

@[simp] theorem moduleClassOf_model (N : SemisimpleModuleModel.{1} ℂ (SU2 k)) :
    moduleClassOf hk N.semisimple N.indecomposable = Quotient.mk _ N :=
  (moduleClassOf_eq_mk_iff hk _ _ N).mpr ⟨ModuleEquivalence.refl _ _⟩

/-- Equality of classes detects module equivalence even when the two
categories do not belong to a common model universe. -/
theorem moduleClassOf_eq_iff {N : Type*} [Category* N] [Abelian N] [Linear ℂ N]
    [MonoidalLeftAction (SU2 k) N] [LinearModuleCategory (SU2 k) N ℂ]
    [FiniteAbelianCategory ℂ N] [Nonempty (SimpleClass N)]
    (tt : ∀ n : N, IsFiniteSemisimple n)
    (jrr : IsIndecomposableSemisimpleAction (C:=SU2 k) (M:=N)) :
    moduleClassOf hk ss irr = moduleClassOf hk tt jrr ↔
      Nonempty (ModuleEquivalence (SU2 k) M N) := by
  rw [← (moduleClassesEquiv hk).injective.eq_iff, Subtype.ext_iff,
    moduleClassesEquiv_classOf, moduleClassesEquiv_classOf]
  exact (module_equiv_iff_rank hk ss irr tt jrr).symm

end CatLib.SlTwo.SU2
