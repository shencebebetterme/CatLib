/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-19 13:50:42 +08:00
-/
module

public import CatLib.CategoryTheory.Abelian.DualRepresentable
public import Mathlib.CategoryTheory.Linear.FunctorCategory

/-! # Natural transformations into dualized representables -/

@[expose] public section
noncomputable section
namespace CatLib.FiniteVectorDual
open CategoryTheory Limits Opposite
open scoped Classical
set_option maxHeartbeats 600000
universe l v
variable {k : Type v} [Field k] {C : Type*} [Category.{v} C] [Abelian C] [Linear k C]
set_option backward.isDefEq.respectTransparency false

variable (k) in
def probeMap {X Y : C} (f : Y ⟶ X) : probe k X ⟶ probe k Y where
  app b := ModuleCat.ofHom (Linear.rightComp k b f).dualMap
  naturality {a b} g := by
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro φ
    apply LinearMap.ext
    intro h
    exact congrArg (show Module.Dual k (a ⟶ X) from φ) (Category.assoc g h f).symm

/-- Test a transformation against the identity map of the representing object. -/
def atIdentity {F : C ⥤ ModuleCat.{v} k} {Y : C} (α : F ⟶ probe k Y) :
    Module.Dual k (F.obj Y) :=
  (Module.Dual.eval k (Y ⟶ Y) (𝟙 Y)).comp (α.app Y).hom

theorem atIdentity_natural {F : C ⥤ ModuleCat.{v} k} {Y : C} (α : F ⟶ probe k Y)
    (b : C) (x : F.obj b) (g : b ⟶ Y) :
    atIdentity α ((F.map g).hom x) =
      (show Module.Dual k (b ⟶ Y) from (α.app b).hom x) g := by
  let d := Module.Dual.eval k (Y ⟶ Y) (𝟙 Y)
  refine (congrArg (fun t => d (ModuleCat.Hom.hom t x)) (α.naturality g)).trans ?_
  exact congrArg (show Module.Dual k (b ⟶ Y) from (α.app b).hom x) (Category.comp_id g)

theorem atIdentity_injective (F : C ⥤ ModuleCat.{v} k) (Y : C) :
    Function.Injective (atIdentity (F := F) (Y := Y)) := by
  intro α β h
  ext b x
  apply LinearMap.ext
  intro g
  exact (atIdentity_natural α b x g).symm.trans
    ((LinearMap.congr_fun h _).trans (atIdentity_natural β b x g))

theorem probeMap_bijective [LocallyFinite k C] (X Y : C) :
    Function.Bijective (probeMap k (X := X) (Y := Y)) := by
  let E := Module.evalEquiv k (Y ⟶ X)
  have eq (f : Y ⟶ X) : atIdentity (probeMap k f) = E f := by
    apply LinearMap.ext
    intro φ
    exact congrArg (show Module.Dual k (Y ⟶ X) from φ) (Category.id_comp f)
  constructor
  · intro f g h
    exact E.injective (by rw [← eq,← eq,h])
  · intro α
    exact ⟨E.symm (atIdentity α),atIdentity_injective _ _ (by rw [eq,E.apply_symm_apply])⟩
end CatLib.FiniteVectorDual
