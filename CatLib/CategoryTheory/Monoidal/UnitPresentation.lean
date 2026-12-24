/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-24 15:53:47 +08:00
-/
module

public import CatLib.CategoryTheory.Monoidal.MultiplicativeCategory

/-! # Changing the presentation of a monoidal category

Kock, [*Elementary remarks on units in monoidal categories*](https://arxiv.org/abs/math/0507349),
3.13 and 3.18. The two presentations store different unit data and impose
different equations on a strong multiplicative functor.
-/

@[expose] public section
noncomputable section
namespace CatLib
open CategoryTheory TensorReassociation
set_option backward.isDefEq.respectTransparency false

universe v u

/-- Either ordinary left and right constraints, or a cancellable idempotent. -/
inductive UnitStyle where
  | lr
  | saavedra

/-- The data required on a particular object by each definition. -/
def UnitStyle.Data (s : UnitStyle) (X : MultiplicativeCat.{v,u}) (I : X.C) :=
  match s with
  | .lr => X.A.LR I
  | .saavedra => X.A.Saavedra I

/-- Identify either form of the data with its cancellable multiplication. -/
def UnitStyle.equiv (s : UnitStyle) (X : MultiplicativeCat.{v,u}) (I : X.C) :
    s.Data X I ≃ X.A.Saavedra I := by
  cases s
  · exact X.A.unitEquiv I
  · exact Equiv.refl _

/-- A monoidal category in one of the two presentations. -/
structure UnitPresentation (s : UnitStyle) where
  base : MultiplicativeCat.{v,u}
  I : base.C
  unit : s.Data base I

namespace UnitPresentation
variable {s : UnitStyle} {X Y : UnitPresentation.{v,u} s}

def saavedra (X : UnitPresentation.{v,u} s) : X.base.A.Saavedra X.I :=
  s.equiv X.base X.I X.unit

def lr (X : UnitPresentation.{v,u} s) : X.base.A.LR X.I := X.saavedra.toLR

/-- The constraint or multiplication test for the chosen presentation. -/
def UnitCondition (f : X.base ⟶ Y.base) (ε : Y.I ≅ f.F.obj X.I) : Prop :=
  match s with
  | .lr => f.p.LRMap X.lr Y.lr ε
  | .saavedra => f.p.SaavedraMap X.saavedra Y.saavedra ε

theorem condition_iff (f : X.base ⟶ Y.base) (ε : Y.I ≅ f.F.obj X.I) :
    UnitCondition (X := X) (Y := Y) f ε ↔ f.p.SaavedraMap X.saavedra Y.saavedra ε := by
  cases s
  · simp only [UnitCondition, Comparison.lrMap_iff_saavedraMap, lr, Saavedra.toLR_toSaavedra]
  · rfl

/-- A strong monoidal functor, retaining the unit comparison itself. -/
structure Hom (X Y : UnitPresentation.{v,u} s) where
  f : X.base ⟶ Y.base
  ε : Y.I ≅ f.F.obj X.I
  condition : UnitCondition (X := X) (Y := Y) f ε

theorem Hom.mul (g : Hom X Y) : g.f.p.SaavedraMap X.saavedra Y.saavedra g.ε :=
  (condition_iff _ _).mp g.condition

theorem Hom.constraints (g : Hom X Y) : g.f.p.LRMap X.lr Y.lr g.ε := by
  rw [Comparison.lrMap_iff_saavedraMap, lr, lr, Saavedra.toLR_toSaavedra, Saavedra.toLR_toSaavedra]
  exact g.mul

/-- Uniqueness of the comparison makes the forgetful functor faithful. -/
theorem Hom.ext {g h : Hom X Y} (e : g.f = h.f) : g = h := by
  obtain ⟨f, φ, hf⟩ := g
  obtain ⟨f', ψ, hf'⟩ := h
  dsimp only at e
  subst f'
  have he := f.p.change_units X.lr Y.lr φ X.lr Y.lr
  have hp : φ = ψ := he.unique (Hom.constraints ⟨_, φ, hf⟩) (Hom.constraints ⟨_, ψ, hf'⟩)
  subst ψ
  rfl

instance : Category (UnitPresentation.{v,u} s) where
  Hom := Hom
  id X := ⟨𝟙 X.base, Iso.refl _, (condition_iff _ _).mpr
    (Comparison.identity_saavedraMap X.saavedra)⟩
  comp g h := ⟨g.f ≫ h.f, h.ε ≪≫ h.f.F.mapIso g.ε, (condition_iff _ _).mpr (g.mul.comp h.mul)⟩
  id_comp _ := Hom.ext (Category.id_comp _)
  comp_id _ := Hom.ext (Category.comp_id _)
  assoc _ _ _ := Hom.ext (Category.assoc _ _ _)

variable (s)

/-- Drop the unit and unit comparison. -/
def forget : UnitPresentation.{v,u} s ⥤ MultiplicativeCat.{v,u} where
  obj X := X.base
  map g := g.f

instance : (forget.{v,u} s).Faithful where
  map_injective h := Hom.ext h

/-- Kock 3.18. The category of units as a functor of the monoidal category. -/
def units : UnitPresentation.{v,u} s ⥤ MultiplicativeCat.{v,max u v} where
  obj X := X.base.units
  map {X Y} g := MultiplicativeCat.Hom.onUnits g.f (g.f.p.lift X.lr Y.lr g.ε)
  map_id _ := MultiplicativeCat.onUnits_id _ _
  map_comp _ _ := MultiplicativeCat.onUnits_comp _ _ _ _ _

variable {s} (t : UnitStyle)

/-- Change the data at the same object of the same category with multiplication. -/
def change (X : UnitPresentation.{v,u} s) : UnitPresentation.{v,u} t :=
  ⟨X.base, X.I, (t.equiv X.base X.I).symm X.saavedra⟩

@[simp] theorem change_saavedra (X : UnitPresentation.{v,u} s) :
    (change t X).saavedra = X.saavedra :=
  (t.equiv X.base X.I).apply_symm_apply _

@[simp] theorem change_change (X : UnitPresentation.{v,u} s) :
    change s (change t X) = X := by
  change UnitPresentation.mk X.base X.I
    ((s.equiv X.base X.I).symm (change t X).saavedra) = X
  rw [change_saavedra, saavedra, Equiv.symm_apply_apply]

/-- Preserve the functor, tensorator and unit comparison literally. -/
def changeFunctor (s t : UnitStyle) : UnitPresentation.{v,u} s ⥤ UnitPresentation.{v,u} t where
  obj := change t
  map {X Y} g := ⟨g.f, g.ε, (condition_iff _ _).mpr (by
    rw [change_saavedra, change_saavedra]
    exact g.mul)⟩
  map_id _ := Hom.ext rfl
  map_comp _ _ := Hom.ext rfl

theorem changeFunctor_comp (s t : UnitStyle) :
    changeFunctor.{v,u} s t ⋙ changeFunctor t s = 𝟭 _ := by
  refine Functor.ext (change_change t) ?_
  intro X Y f
  apply (forget s).map_injective
  rw [Functor.map_comp, Functor.map_comp, eqToHom_map, eqToHom_map]
  change f.f = 𝟙 _ ≫ f.f ≫ 𝟙 _
  rw [Category.id_comp, Category.comp_id]

/-- Kock 3.13 on objects and 1-morphisms. -/
def categoryIso : Cat.of (UnitPresentation.{v,u} .lr) ≅ Cat.of (UnitPresentation.{v,u} .saavedra) where
  hom := (changeFunctor .lr .saavedra).toCatHom
  inv := (changeFunctor .saavedra .lr).toCatHom
  hom_inv_id := Cat.Hom.ext (changeFunctor_comp _ _)
  inv_hom_id := Cat.Hom.ext (changeFunctor_comp _ _)

end UnitPresentation
end CatLib
