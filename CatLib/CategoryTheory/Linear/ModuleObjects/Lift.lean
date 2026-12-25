/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-25 11:23:41 +08:00
-/
module

public import CatLib.CategoryTheory.Linear.ModuleObjects.Basic

/-! # Induced functors on module objects
-/

@[expose] public section
noncomputable section
namespace CatLib.ModuleObjects
open CategoryTheory Category Limits
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000

universe u v w
variable {k K : Type*} [CommRing k] [Ring K] [Algebra k K]
  {C D : Type*} [Category* C] [Category* D] [Preadditive C] [Preadditive D]
  [Linear k C] [Linear k D]

variable (k) (F : C ⥤ D) [F.Additive] [F.Linear k]

/-- Apply a linear functor to endomorphisms. -/
def mapEnd (X : C) : End X →ₐ[k] End (F.obj X) where
  toFun t := .of (F.map t.asHom)
  map_one' := End.ext (F.map_id _)
  map_mul' x y := End.ext (F.map_comp _ _)
  map_zero' := End.ext (F.map_zero _ _)
  map_add' x y := End.ext F.map_add
  commutes' r := by
    rw [Algebra.algebraMap_eq_smul_one, Algebra.algebraMap_eq_smul_one]
    apply End.ext
    exact (F.map_smul r (𝟙 X)).trans (by rw [F.map_id]; rfl)

variable (K) in
/-- Davydov's functor F_K. -/
def lift : ModuleObjects k K C ⥤ ModuleObjects k K D where
  obj X := ⟨F.obj X.obj, (mapEnd k F _).comp X.ρ⟩
  map f := ⟨F.map (hom f), fun a => by
    change F.map _ ≫ _ = _ ≫ F.map _
    erw [← F.map_comp, ← F.map_comp, comm f a]
    rfl⟩
  map_id _ := ext (F.map_id _)
  map_comp f g := ext (F.map_comp _ _)

variable {k}

@[simp] theorem lift_obj (X : ModuleObjects k K C) : ((lift k _ F).obj X).obj = F.obj X.obj := rfl

@[simp] theorem lift_ρ (X : ModuleObjects k K C) (a : K) :
    (((lift k _ F).obj X).ρ a).asHom = F.map (X.ρ a).asHom := rfl

@[simp] theorem lift_map {X Y : ModuleObjects k K C} (f : X ⟶ Y) :
    hom ((lift k _ F).map f) = F.map (hom f) := rfl

variable (k K)

instance : (lift k K F).Additive where map_add := ext F.map_add

instance : (lift k K F).Linear k where map_smul _ r := ext (F.map_smul r _)

theorem lift_forget : lift k K F ⋙ forget k K D = forget k K C ⋙ F := rfl

variable {k K}

@[reassoc] theorem natural (s : End (lift k K F)) {X Y : ModuleObjects k K C} (f : X ⟶ Y) :
    F.map (hom f) ≫ hom (s.asHom.app Y) = hom (s.asHom.app X) ≫ F.map (hom f) :=
  congrArg hom (s.asHom.naturality f)

end CatLib.ModuleObjects
