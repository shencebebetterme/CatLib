/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 12:32:55 +08:00
-/
module

public import CatLib.TensorCategory.Module.OrbitEquivalence
public import CatLib.TensorCategory.Module.RestrictStable

/-! # Restricting module equivalences to action components

Given corresponding orbit labels, the equivalence restricts to a
module equivalence of the two indecomposable components. The restriction
preserves identities and composition by definition. A module
natural isomorphism restricts by evaluating its original components.
-/

@[expose] public section
noncomputable section
namespace CatLib.ModuleEquivalence
open CategoryTheory MonoidalCategory
open scoped CatLib.SerreSubcategory
set_option backward.isDefEq.respectTransparency false

variable (k : Type*) [Field k] {C M N : Type*} [Category* C]
    [MonoidalCategory C] [RigidCategory C] [Abelian C] [Linear k C] [EnoughProjectives C]
    [Category* M] [Abelian M] [MonoidalLeftAction C M] [Linear k M] [LinearModuleCategory C M k]
    [Category* N] [Abelian N] [MonoidalLeftAction C N] [Linear k N] [LinearModuleCategory C N k]
    (hM : IsExactModuleAction C M) (hN : IsExactModuleAction C N)
    (E : ModuleEquivalence C M N) {o : ActionOrbit k hM} {p : ActionOrbit k hN}

/-- Restrict the equivalence to a pair of matched orbits.
The target label can be specified independently of its proof of equality. -/
def componentEquivalence (w : E.orbitEquiv k hM hN o = p) :
    letI := fullSubcategoryAction _ (actionComponent.stable k hM o)
    letI := fullSubcategoryAction _ (actionComponent.stable k hN p)
    ModuleEquivalence C (actionComponent k hM o).FullSubcategory
      (actionComponent k hN p).FullSubcategory :=
  E.restrict (actionComponent.stable k hM o) (actionComponent.stable k hN p)
    (fun m => w ▸ E.actionComponent_iff k hM hN o m)

/-- The square of inclusions commutes as a square of module functors. -/
def componentInclusion (w : E.orbitEquiv k hM hN o = p) :
    letI := fullSubcategoryAction _ (actionComponent.stable k hM o)
    letI := fullSubcategoryAction _ (actionComponent.stable k hN p)
    (E.componentEquivalence k hM hN w).toModuleFunctor.comp
        (fullSubcategoryModuleInclusion _ (actionComponent.stable k hN p)) ≅
      (fullSubcategoryModuleInclusion _ (actionComponent.stable k hM o)).comp E.toModuleFunctor :=
  ModuleFunctor.restrictInclusion (actionComponent.stable k hM o) (actionComponent.stable k hN p)
    (F := E.toModuleFunctor) (fun m => (show actionComponent k hN p (E.toFunctor.obj m.obj) from
      w ▸ (E.actionComponent_iff k hM hN o m.obj).mpr m.property))

/-- Restricting isomorphic module equivalences yields isomorphic module equivalences. -/
def componentIso {E F : ModuleEquivalence C M N} (a : E.toModuleFunctor ≅ F.toModuleFunctor)
    (w : E.orbitEquiv k hM hN o = p) :
    letI := fullSubcategoryAction _ (actionComponent.stable k hM o)
    letI := fullSubcategoryAction _ (actionComponent.stable k hN p)
    (E.componentEquivalence k hM hN w).toModuleFunctor ≅
      (F.componentEquivalence k hM hN (o := o) (p := p) (by
        rw [← orbitEquiv_congr k hM hN (E := E) (F := F) (ModuleFunctor.forget.mapIso a), w])).toModuleFunctor := by
  letI := fullSubcategoryAction _ (actionComponent.stable k hM o)
  letI := fullSubcategoryAction _ (actionComponent.stable k hN p)
  apply ModuleFunctor.restrictIso _ _ _ _ a

/-- Restriction preserves the identity equivalence. -/
theorem componentEquivalence_refl (i : ActionOrbit k hM) :
    letI := fullSubcategoryAction _ (actionComponent.stable k hM i)
    (refl C M).componentEquivalence k hM hM (o := i) (p := i)
      (by rw [orbitEquiv_refl]; rfl) = refl C (actionComponent k hM i).FullSubcategory := rfl

variable {L : Type*} [Category* L] [Abelian L] [MonoidalLeftAction C L]
    [Linear k L] [LinearModuleCategory C L k] (hL : IsExactModuleAction C L)

/-- Composition of the restricted equivalences agrees with restriction of the composite. -/
theorem componentEquivalence_trans (F : ModuleEquivalence C N L) {r : ActionOrbit k hL}
    (u : E.orbitEquiv k hM hN o = p) (v : F.orbitEquiv k hN hL p = r) :
    letI := fullSubcategoryAction _ (actionComponent.stable k hM o)
    letI := fullSubcategoryAction _ (actionComponent.stable k hN p)
    letI := fullSubcategoryAction _ (actionComponent.stable k hL r)
    (E.componentEquivalence k hM hN u).trans (F.componentEquivalence k hN hL v) =
    (E.trans F).componentEquivalence k hM hL (o := o) (p := r)
      (by rw [orbitEquiv_trans k hM hN hL, Equiv.trans_apply, u, v]) := rfl

end CatLib.ModuleEquivalence
