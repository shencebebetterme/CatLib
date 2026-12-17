/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-18 07:37:10 +08:00
-/
module

public import CatLib.CategoryTheory.Monoidal.Bimonad.LeftAntipode
public import CatLib.CategoryTheory.Monoidal.Bimonad.RightAntipode

/-! # Antipodes reverse the monad multiplication -/

@[expose] public section
namespace CatLib.Bimonad
open CategoryTheory MonoidalCategory Functor.OplaxMonoidal
set_option backward.isDefEq.respectTransparency false
universe v u
variable {C : Type u} [Category.{v} C] [MonoidalCategory C]

variable {T : Monad C} [IsBimonad T]

namespace LeftAntipode
variable [RightRigidCategory C] (s : LeftAntipode T)

theorem unit (X : C) : T.η.app ((T.obj X)ᘁ) ≫ s.app X = (T.η.app X)ᘁ := by
  have h : T.η.app ((T.obj X)ᘁ) ≫ s.action (T.free.obj X) = 𝟙 _ :=
    (Compatible.second (T.free.obj X) (s.compatible _)).unit
  rw [← s.recover,← Category.assoc,h,Category.id_comp]

theorem mul (X : C) : T.μ.app ((T.obj X)ᘁ) ≫ s.app X =
    T.map (T.map ((T.μ.app X)ᘁ)) ≫ T.map (s.app (T.obj X)) ≫ s.app X := by
  have h : T.μ.app ((T.obj X)ᘁ) ≫ s.action (T.free.obj X) =
      T.map (s.action (T.free.obj X)) ≫ s.action (T.free.obj X) :=
    (Compatible.second (T.free.obj X) (s.compatible _)).assoc
  rw [← Functor.map_comp_assoc]
  change _ = T.map (s.action (T.free.obj X)) ≫ s.app X
  rw [← s.recover,← Category.assoc,h,Category.assoc]

theorem freeMate (M : T.Algebra) [HasRightDual M.A] {b : T.obj (M.Aᘁ) ⟶ M.Aᘁ}
    (h : Compatible T.toFunctor M.a b) {X : C} (f : X ⟶ M.A) :
    T.map ((T.map f ≫ M.a)ᘁ) ≫ s.app X = b ≫ fᘁ := by
  let p : T.free.obj X ⟶ M := ⟨T.map f ≫ M.a,by
    simp [← M.assoc, ← T.μ.naturality_assoc]⟩
  have e : T.map ((T.map f ≫ M.a)ᘁ) ≫ s.action (T.free.obj X) = b ≫ (T.map f ≫ M.a)ᘁ :=
    Compatible.right_natural (M := T.free.obj X) (N := M) (s.compatible _) h p
  rw [← s.recover,← Category.assoc,e,Category.assoc,← comp_rightAdjointMate,
    ← Category.assoc (T.η.app X),← T.unit_naturality,Category.assoc,M.unit,Category.comp_id]

end LeftAntipode

namespace RightAntipode
variable [LeftRigidCategory C] (s : RightAntipode T)

theorem unit (X : C) : T.η.app (ᘁ(T.obj X)) ≫ s.app X = ᘁ(T.η.app X) := by
  have h : T.η.app (ᘁ(T.obj X)) ≫ s.action (T.free.obj X) = 𝟙 _ :=
    (Compatible.first (T.free.obj X) (s.compatible _)).unit
  rw [← s.recover,← Category.assoc,h,Category.id_comp]

theorem mul (X : C) : T.μ.app (ᘁ(T.obj X)) ≫ s.app X =
    T.map (T.map (ᘁ(T.μ.app X))) ≫ T.map (s.app (T.obj X)) ≫ s.app X := by
  have h : T.μ.app (ᘁ(T.obj X)) ≫ s.action (T.free.obj X) =
      T.map (s.action (T.free.obj X)) ≫ s.action (T.free.obj X) :=
    (Compatible.first (T.free.obj X) (s.compatible _)).assoc
  rw [← Functor.map_comp_assoc]
  change _ = T.map (s.action (T.free.obj X)) ≫ s.app X
  rw [← s.recover,← Category.assoc,h,Category.assoc]

theorem freeMate (M : T.Algebra) [HasLeftDual M.A] {b : T.obj (ᘁM.A) ⟶ ᘁM.A}
    (h : Compatible T.toFunctor b M.a) {X : C} (f : X ⟶ M.A) :
    T.map (ᘁ(T.map f ≫ M.a)) ≫ s.app X = b ≫ ᘁf := by
  let p : T.free.obj X ⟶ M := ⟨T.map f ≫ M.a,by
    simp [← M.assoc, ← T.μ.naturality_assoc]⟩
  have e : T.map (ᘁ(T.map f ≫ M.a)) ≫ s.action (T.free.obj X) = b ≫ ᘁ(T.map f ≫ M.a) :=
    Compatible.left_natural (M := T.free.obj X) (N := M) (s.compatible _) h p
  rw [← s.recover,← Category.assoc,e,Category.assoc,← comp_leftAdjointMate,
    ← Category.assoc (T.η.app X),← T.unit_naturality,Category.assoc,M.unit,Category.comp_id]

end RightAntipode

end CatLib.Bimonad
