/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-19 17:16:04 +08:00
-/
module

public import CatLib.TensorCategory.Module.MoritaLineator
public import CatLib.TensorCategory.Center.Intertwining

/-! # Conjugate right translations give equivalent bimodule categories -/

@[expose] public section
noncomputable section
namespace CatLib.MoritaDualEquivalence
open CategoryTheory MonoidalCategory MonoidalLeftAction MonoidalOpposite Limits
open Functor.LaxMonoidal
open scoped MonoidalLeftAction MonoidalRightAction
attribute [local instance] MonoidalLeftAction.monoidalOppositeLeftAction
set_option maxHeartbeats 1600000
set_option maxRecDepth 4600
set_option backward.isDefEq.respectTransparency false
variable {k : Type*} [Field k]
    {C D M : Type*} [Category* C] [Category* D] [Category* M]
    [Abelian C] [Abelian D] [Abelian M]
    [Linear k C] [Linear k D] [Linear k M]
    [MonoidalCategory C] [MonoidalCategory D] [MonoidalLeftAction C M]
    (e : MoritaDualEquivalence (C := C) (D := D) k M)
    (d : MoritaDualEquivalence (C := C) (D := D) k M)
local notation "R" => e.equiv.functor
local notation "S" => d.equiv.functor

open CentralEnd.Inner
variable {m : DualModuleCategory C M k}

def comparisonOfIntertwiner (s : Intertwiner (S) (R) m) :
    Comparison e d m.unmop.obj where
  iso X := ((rightExactModuleFunctor C M M k).ι).mapIso (s.iso X).unmop
  natural {X Y} f n := congrArg (fun g => g.unmop.hom.hom.app n) (s.natural f)
  tensor X Y n := by
    have h := congrArg (fun g => g.unmop.hom.hom.app n) (s.tensor X Y)
    change _ = 𝟙 _ ≫ ((S).obj X).unmop.obj.toFunctor.map ((s.iso Y).hom.unmop.hom.hom.app n) ≫
      𝟙 _ ≫ (s.iso X).hom.unmop.hom.hom.app (((R).obj Y).unmop.obj.toFunctor.obj n) ≫
      𝟙 _ ≫ m.unmop.obj.toFunctor.map ((μ (R) X Y).unmop.hom.hom.app n) at h
    rw [Category.id_comp,Category.id_comp,Category.id_comp] at h
    exact h

omit [Abelian C] [Linear k C] in
theorem endofunctor_equivalence (h : IsTensorInvertible m) :
    m.unmop.obj.toFunctor.IsEquivalence := by
  obtain ⟨n,⟨a⟩,⟨b⟩⟩ := h
  let P := (rightExactModuleFunctor C M M k).ι ⋙ ModuleFunctor.forget
  let E := CategoryTheory.Equivalence.mk m.unmop.obj.toFunctor n.unmop.obj.toFunctor
    (P.mapIso b.unmop).symm (P.mapIso a.unmop)
  exact E.isEquivalence_functor

omit [Abelian C] in
theorem equivalent_of_intertwiner (h : IsTensorInvertible m) (s : Intertwiner (S) (R) m) :
    Nonempty (@BimoduleCategoryEquivalence C D M M _ _ _ _ _ _ _ _
      e.rightAction d.rightAction e.bimoduleCategory d.bimoduleCategory) := by
  let := endofunctor_equivalence h
  exact ⟨(comparisonOfIntertwiner e d s).equivalence⟩

end CatLib.MoritaDualEquivalence
