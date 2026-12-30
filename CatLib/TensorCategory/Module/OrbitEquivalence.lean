/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 12:30:05 +08:00
-/
module

public import CatLib.CategoryTheory.Abelian.SubquotientEquivalence
public import CatLib.TensorCategory.Module.Components
public import CatLib.TensorCategory.Module.ModuleEquivalence
public import CatLib.TensorCategory.Module.ModuleEquivalenceComposition

/-! # Naturality of the orbit decomposition

The action orbits of an exact module category (EGNO §7.6) are functorial
under module equivalences. The bijection of orbits is unchanged under
natural isomorphisms of the underlying functors. Detecting membership in
a component uses all simple subquotients, including those outside the
socle and the top. No semisimplicity or finiteness of the orbit set is
required.
-/

@[expose] public section
noncomputable section
namespace CatLib.ModuleEquivalence
open CategoryTheory MonoidalCategory MonoidalLeftAction
open scoped MonoidalLeftAction
set_option backward.isDefEq.respectTransparency false

variable {C M N : Type*} [Category* C] [MonoidalCategory C]
    [Category* M] [Abelian M] [MonoidalLeftAction C M]
    [Category* N] [Abelian N] [MonoidalLeftAction C N]

/-- The lineator identifies the two presentations of a translated subquotient. -/
theorem actionReachable_iff (E : ModuleEquivalence C M N) (i j : SimpleClass M) :
    ActionReachable C (SimpleClass.mapEquivalence E.toFunctor i)
      (SimpleClass.mapEquivalence E.toFunctor j) ↔ ActionReachable C i j := by
  apply exists_congr
  intro X
  exact (IsSubquotientOf.congr (SimpleClass.mapRepIso E.toFunctor j)
    ((actionLeft N X).mapIso (SimpleClass.mapRepIso E.toFunctor i) ≪≫
      Functor.LeftLinear.μₗIso E.toFunctor X i.rep)).trans
        (IsSubquotientOf.map_iff E.toFunctor _ _)

variable (k : Type*) [Field k] [RigidCategory C] [Abelian C] [Linear k C] [EnoughProjectives C]
    [Linear k M] [LinearModuleCategory C M k] [Linear k N] [LinearModuleCategory C N k]
    (hM : IsExactModuleAction C M) (hN : IsExactModuleAction C N)

/-- The bijection on action orbits induced by a module equivalence. -/
def orbitEquiv (E : ModuleEquivalence C M N) : ActionOrbit k hM ≃ ActionOrbit k hN :=
  Quotient.congr (SimpleClass.equivOfEquivalence E.toFunctor.asEquivalence)
    fun i j => (E.actionReachable_iff i j).symm

@[simp] theorem orbitEquiv_mk (E : ModuleEquivalence C M N) (i : SimpleClass M) :
    E.orbitEquiv k hM hN (Quotient.mk _ i) =
      Quotient.mk _ (SimpleClass.mapEquivalence E.toFunctor i) := rfl

@[simp] theorem orbitEquiv_refl :
    (refl C M).orbitEquiv k hM hM = Equiv.refl _ := by
  ext o
  induction o using Quotient.inductionOn with
  | _ i =>
    exact congrArg (Quotient.mk _) (SimpleClass.mapEquivalence_id i)

@[simp] theorem orbitEquiv_inverse (E : ModuleEquivalence C M N) :
    E.inverse.orbitEquiv k hN hM = (E.orbitEquiv k hM hN).symm := by
  ext o
  induction o using Quotient.inductionOn with
  | _ i => rfl

theorem orbitEquiv_trans {P : Type*} [Category* P] [Abelian P] [MonoidalLeftAction C P]
    [Linear k P] [LinearModuleCategory C P k] (hP : IsExactModuleAction C P)
    (E : ModuleEquivalence C M N) (F : ModuleEquivalence C N P) :
    (E.trans F).orbitEquiv k hM hP =
      (E.orbitEquiv k hM hN).trans (F.orbitEquiv k hN hP) := by
  ext o
  induction o using Quotient.inductionOn with
  | _ i =>
    exact congrArg (Quotient.mk _) (SimpleClass.mapEquivalence_comp E.toFunctor F.toFunctor i)

/-- The orbit correspondence depends only on the underlying functor up to natural isomorphism. -/
theorem orbitEquiv_congr {E F : ModuleEquivalence C M N} (a : E.toFunctor ≅ F.toFunctor) :
    E.orbitEquiv k hM hN = F.orbitEquiv k hM hN := by
  ext o
  induction o using Quotient.inductionOn with
  | _ i => exact congrArg (Quotient.mk _) (SimpleClass.mapEquivalence_congr a i)

/-- The equivalence preserves and reflects the whole Serre component. -/
theorem actionComponent_iff (E : ModuleEquivalence C M N) (o : ActionOrbit k hM) (m : M) :
    actionComponent k hN (E.orbitEquiv k hM hN o) (E.toFunctor.obj m) ↔
      actionComponent k hM o m := by
  have sub (i : SimpleClass M) :
      IsSubquotientOf (SimpleClass.mapEquivalence E.toFunctor i).rep (E.toFunctor.obj m) ↔
        IsSubquotientOf i.rep m :=
    (IsSubquotientOf.congr (SimpleClass.mapRepIso E.toFunctor i) (Iso.refl _)).trans
      (IsSubquotientOf.map_iff E.toFunctor _ _)
  constructor
  · intro hy i s
    exact (E.orbitEquiv k hM hN).injective (hy _ ((sub i).mpr s))
  · intro hx j s
    obtain ⟨i, rfl⟩ := (SimpleClass.equivOfEquivalence E.toFunctor.asEquivalence).surjective j
    exact congrArg (E.orbitEquiv k hM hN) (hx i ((sub i).mp s))

end CatLib.ModuleEquivalence
