/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-18 14:03:18 +08:00
-/
module

public import CatLib.CategoryTheory.Monoidal.Bimonad.Basic
public import Mathlib.CategoryTheory.Monad.Monadicity

/-! # Polyads and their modules

A polyad is a lax diagram of categories. Multiplication accepts a
specified composite and a proof identifying it with the composite in
the source. This lets both paths of the associativity law end in the
same functor without transporting a dependent natural transformation.
-/

@[expose] public section
noncomputable section
namespace CatLib
open CategoryTheory Limits MonoidalCategory
set_option backward.isDefEq.respectTransparency false
universe u v w r
variable {D : Type u} [Category.{v} D] (C : D → Type w) [∀ i, Category.{r} (C i)]

structure Polyad where
  F {i j : D} (a : j ⟶ i) : C j ⥤ C i
  unit (i : D) : 𝟭 (C i) ⟶ F (𝟙 i)
  mul {i j k : D} (a : j ⟶ i) (b : k ⟶ j) {c : k ⟶ i} (h : b ≫ a = c) : F b ⋙ F a ⟶ F c
  left {i j : D} (a : j ⟶ i) (X : C j) :
    (unit i).app ((F a).obj X) ≫ (mul (𝟙 i) a (Category.comp_id a)).app X = 𝟙 _
  right {i j : D} (a : j ⟶ i) (X : C j) :
    (F a).map ((unit j).app X) ≫ (mul a (𝟙 j) (Category.id_comp a)).app X = 𝟙 _
  assoc {i j k l : D} (a : j ⟶ i) (b : k ⟶ j) (c : l ⟶ k)
      {ab : k ⟶ i} {bc : l ⟶ j} {abc : l ⟶ i}
      (p : b ≫ a = ab) (q : c ≫ b = bc) (s : bc ≫ a = abc) (t : c ≫ ab = abc) (X : C l) :
    (F a).map ((mul b c q).app X) ≫ (mul a bc s).app X =
      (mul a b p).app ((F c).obj X) ≫ (mul ab c t).app X

namespace Polyad
attribute [reassoc] left right assoc
variable {C} (T : Polyad C) {i j k l : D}

abbrev src (a : j ⟶ i) := T.mul a (𝟙 j) (Category.id_comp a)
abbrev tgt (a : j ⟶ i) := T.mul (𝟙 i) a (Category.comp_id a)

/-- Each identity arrow gives a monad on the corresponding category. -/
def diag (i : D) : Monad (C i) where
  toFunctor := T.F (𝟙 i)
  η := T.unit i
  μ := T.src (𝟙 i)
  assoc := T.assoc _ _ _ (Category.id_comp _) (Category.id_comp _)
    (Category.id_comp _) (Category.id_comp _)
  left_unit := T.left (𝟙 i)
  right_unit := T.right (𝟙 i)

abbrev Fiber (i : D) := (T.diag i).Algebra

/-- A section with a compatible structure map for each arrow. -/
structure Module where
  obj (i : D) : C i
  act {i j : D} (a : j ⟶ i) : (T.F a).obj (obj j) ⟶ obj i
  unit (i : D) : (T.unit i).app (obj i) ≫ act (𝟙 i) = 𝟙 _
  mul {i j k : D} (a : j ⟶ i) (b : k ⟶ j) {c : k ⟶ i} (h : b ≫ a = c) :
    (T.F a).map (act b) ≫ act a = (T.mul a b h).app (obj k) ≫ act c

namespace Module
variable {T}

@[ext] structure Hom (X Y : T.Module) where
  f (i : D) : X.obj i ⟶ Y.obj i
  comm {i j : D} (a : j ⟶ i) : (T.F a).map (f j) ≫ Y.act a = X.act a ≫ f i

attribute [reassoc] unit mul Hom.comm

@[simps] instance : Category T.Module where
  Hom := Hom
  id X := ⟨fun _ => 𝟙 _,by intros; simp⟩
  comp f g := ⟨fun i => f.f i ≫ g.f i,by
    intro i j a
    rw [Functor.map_comp,Category.assoc,g.comm,← Category.assoc,f.comm,Category.assoc]⟩
  id_comp f := Hom.ext (by funext; simp)
  comp_id f := Hom.ext (by funext; simp)
  assoc f g h := Hom.ext (by funext; simp)

/-- Restriction to one identity monad. -/
def fiber (X : T.Module) (i : D) : T.Fiber i :=
  ⟨X.obj i,X.act (𝟙 i),X.unit i,(X.mul (𝟙 i) (𝟙 i) (Category.id_comp _)).symm⟩

end Module

/-- In an action-type polyad every comparison is invertible. -/
def ActionType : Prop :=
  (∀ i X, IsIso ((T.unit i).app X)) ∧
    ∀ ⦃i j k : D⦄ (a : j ⟶ i) (b : k ⟶ j) {c : k ⟶ i} (p : b ≫ a = c) (X : C k),
      IsIso ((T.mul a b p).app X)

/-- Reflexive coequalizers suffice to form the lift. -/
class Exact (T : Polyad C) : Prop where
  has (i : D) : HasReflexiveCoequalizers (C i)
  preserves {i j : D} (a : j ⟶ i) : Monad.PreservesColimitOfIsReflexivePair (T.F a)

end Polyad
end CatLib
