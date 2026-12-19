/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-19 17:14:37 +08:00
-/
module

public import CatLib.TensorCategory.Module.LineatorUnit
public import CatLib.TensorCategory.Module.BimoduleInverse

/-! # Bimodule equivalences from comparisons of right translations -/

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
    {C D M N : Type*} [Category* C] [Category* D] [Category* M] [Category* N]
    [Abelian C] [Abelian D] [Abelian M] [Abelian N]
    [Linear k C] [Linear k D] [Linear k M] [Linear k N]
    [MonoidalCategory C] [MonoidalCategory D] [MonoidalLeftAction C M] [MonoidalLeftAction C N]
    (e : MoritaDualEquivalence (C := C) (D := D) k M)
    (d : MoritaDualEquivalence (C := C) (D := D) k N)
local notation "R" => e.equiv.functor
local notation "S" => d.equiv.functor

/-- A comparison of right translations, expressed entirely in left
module functors. The tensor diagram suffices to recover the unit. -/
structure Comparison (F : ModuleFunctor C M N) where
  iso : ∀ X, F.comp ((S).obj X).unmop.obj ≅ ((R).obj X).unmop.obj.comp F
  natural : ∀ {X Y} (f : X ⟶ Y) (m : M),
    ((S).map f).unmop.hom.hom.app (F.toFunctor.obj m) ≫ (iso Y).hom.hom.app m =
      (iso X).hom.hom.app m ≫ F.toFunctor.map (((R).map f).unmop.hom.hom.app m)
  tensor : ∀ X Y (m : M),
    (μ (S) X Y).unmop.hom.hom.app (F.toFunctor.obj m) ≫ (iso (X ⊗ Y)).hom.hom.app m =
      ((S).obj X).unmop.obj.toFunctor.map ((iso Y).hom.hom.app m) ≫
        (iso X).hom.hom.app (((R).obj Y).unmop.obj.toFunctor.obj m) ≫
        F.toFunctor.map ((μ (R) X Y).unmop.hom.hom.app m)

variable {e d} {F : ModuleFunctor C M N} (t : Comparison e d F)

def Comparison.atObject (X : Dᴹᵒᵖ) (m : M) :
    ((S).obj X).unmop.obj.toFunctor.obj (F.toFunctor.obj m) ≅
      F.toFunctor.obj (((R).obj X).unmop.obj.toFunctor.obj m) :=
  (ModuleFunctor.forget.mapIso (t.iso X)).app m

def Comparison.bimodule :
    letI := e.rightAction
    letI := e.bimoduleCategory
    letI := d.rightAction
    letI := d.bimoduleCategory
    BimoduleFunctor C D M N := by
  let := e.rightAction
  let := e.bimoduleCategory
  let := d.rightAction
  let := d.bimoduleCategory
  let r : F.toFunctor.LeftLinear Dᴹᵒᵖ := ModuleLineator.ofTensor (C := Dᴹᵒᵖ) F.toFunctor
    t.atObject (fun f m => t.natural f m) (fun X _ _ f => (t.iso X).hom.hom.naturality f) (by
      intro X Y m
      change (𝟙 _ ≫ 𝟙 _ ≫ (μ (S) X Y).unmop.hom.hom.app (F.toFunctor.obj m)) ≫ _ =
        _ ≫ _ ≫ F.toFunctor.map (𝟙 _ ≫ 𝟙 _ ≫ (μ (R) X Y).unmop.hom.hom.app m)
      rw [Category.id_comp,Category.id_comp,Category.id_comp,Category.id_comp]
      exact t.tensor X Y m)
  refine { toModuleFunctor := F, rightLinear := r, interchange := ?_ }
  intro X m Y
  have a := (t.iso (mop Y)).hom.comm X m
  exact (Category.assoc _ _ _).symm.trans a

def Comparison.equivalence [F.toFunctor.IsEquivalence] :
    letI := e.rightAction
    letI := e.bimoduleCategory
    letI := d.rightAction
    letI := d.bimoduleCategory
    BimoduleCategoryEquivalence C D M N := by
  let := e.rightAction
  let := e.bimoduleCategory
  let := d.rightAction
  let := d.bimoduleCategory
  let : t.bimodule.toFunctor.IsEquivalence := ‹F.toFunctor.IsEquivalence›
  exact t.bimodule.asEquivalence

end CatLib.MoritaDualEquivalence
