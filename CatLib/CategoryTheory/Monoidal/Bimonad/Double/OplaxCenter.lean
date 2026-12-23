/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-23 17:02:13 +08:00
-/
module

public import CatLib.CategoryTheory.Monoidal.Bimonad.Double.OplaxMonad
public import Mathlib.CategoryTheory.IsoCat

/-! # The category of crossings relative to an opmonoidal endofunctor -/

@[expose] public section
noncomputable section
namespace CatLib.HopfDouble
open CategoryTheory MonoidalCategory Category
set_option backward.isDefEq.respectTransparency false
universe v u
variable {C : Type u} [Category.{v} C] [MonoidalCategory C]
namespace Centralizer
variable {T : C ⥤ C} (P : Centralizer T) [T.OplaxMonoidal]
open Functor.OplaxMonoidal

def UnitLaw (X : C) (p : Family (tensorLeft X) T X) : Prop :=
  p.app (𝟙_ C) ≫ η T ▷ X ≫ (λ_ X).hom = (ρ_ X).hom

/-- A crossing with T. Its components need not be invertible. -/
structure Object (T : C ⥤ C) [T.OplaxMonoidal] where
  X : C
  p : Family (tensorLeft X) T X
  unit : UnitLaw X p
  tensor : TensorLaw X p

namespace Object

structure Hom (M N : Object T) where
  f : M.X ⟶ N.X
  comm (Y : C) : f ▷ Y ≫ N.p.app Y = M.p.app Y ≫ T.obj Y ◁ f

@[ext] theorem Hom.ext {M N : Object T} {f g : Hom M N} (h : f.f = g.f) : f = g := by
  cases f
  cases g
  congr

instance : Category (Object T) where
  Hom := Hom
  id M := ⟨𝟙 _,fun Y => by simp⟩
  comp f g := ⟨f.f ≫ g.f,fun Y => by
    rw [comp_whiskerRight,assoc,g.comm,← assoc,f.comm,assoc,whiskerLeft_comp]⟩
  id_comp _ := Hom.ext (id_comp _)
  comp_id _ := Hom.ext (comp_id _)
  assoc _ _ _ := Hom.ext (assoc _ _ _)

variable (T) in
def forget : Object T ⥤ C where
  obj M := M.X
  map f := f.f

instance : (forget T).Faithful where
  map_injective := fun h => Hom.ext h

end Object

theorem action_unit_iff (X : C) (r : (P X).obj ⟶ X) :
    P.unit X ≫ r = 𝟙 X ↔ UnitLaw X ((P X).part.post r) := by
  unfold UnitLaw unit
  rw [assoc,assoc,assoc,← leftUnitor_naturality,← whisker_exchange_assoc,
    Family.post_app,assoc,← cancel_epi (ρ_ X).hom]
  simp

omit [T.OplaxMonoidal] in
theorem comm_iff {X Y : C} (r : (P X).obj ⟶ X) (s : (P Y).obj ⟶ Y) (f : X ⟶ Y) :
    P.map f ≫ s = r ≫ f ↔ ∀ V, f ▷ V ≫ ((P Y).part.post s).app V =
      ((P X).part.post r).app V ≫ T.obj V ◁ f := by
  constructor
  · intro h V
    rw [Family.post_app,Family.post_app,← P.natural_assoc,← whiskerLeft_comp,h,
      whiskerLeft_comp,assoc]
  · intro h
    apply (P X).hom_ext
    intro V
    rw [whiskerLeft_comp,whiskerLeft_comp,P.natural_assoc,← assoc _ (T.obj V ◁ r)]
    exact h V

variable [RightRigidCategory C]

def toCenter : P.oplaxMonad.Algebra ⥤ Object T where
  obj M := ⟨M.A,(P M.A).part.post M.a,(P.action_unit_iff _ _).mp M.unit,
    (P.action_tensor_iff _ _).mp M.assoc⟩
  map f := ⟨f.f,(P.comm_iff _ _ _).mp f.h⟩

instance : P.toCenter.Faithful where
  map_injective h := Monad.Algebra.Hom.ext (congrArg Object.Hom.f h)

instance : P.toCenter.Full where
  map_surjective {M N} f :=
    ⟨⟨f.f,(P.comm_iff M.a N.a _).mpr f.comm⟩,rfl⟩

theorem toCenter_bijective : Function.Bijective P.toCenter.obj := by
  constructor
  · rintro ⟨X,a,u,v⟩ ⟨Y,b,w,t⟩ h
    have e : X = Y := congrArg Object.X h
    subst Y
    change Object.mk X ((P X).part.post a) _ _ = Object.mk X ((P X).part.post b) _ _ at h
    injection h with _ e
    have eq : a = b := ((P X).bij X).injective e
    subst b
    rfl
  · rintro ⟨X,p,u,v⟩
    obtain ⟨r,rfl⟩ := ((P X).bij X).surjective p
    exact ⟨⟨X,r,(P.action_unit_iff _ _).mpr u,(P.action_tensor_iff _ _).mpr v⟩,rfl⟩

instance : P.toCenter.IsIso where
  bijective_obj := P.toCenter_bijective

def centerIso : IsoCat P.oplaxMonad.Algebra (Object T) := P.toCenter.asIsomorphism

theorem over : P.toCenter ⋙ Object.forget T = P.oplaxMonad.forget := rfl

theorem inverse_over : P.centerIso.inverse ⋙ P.oplaxMonad.forget = Object.forget T := by
  change P.centerIso.inverse ⋙ P.centerIso.functor ⋙ Object.forget T = _
  rw [← Functor.assoc,P.centerIso.counit_eq,Functor.id_comp]

end Centralizer
end CatLib.HopfDouble
