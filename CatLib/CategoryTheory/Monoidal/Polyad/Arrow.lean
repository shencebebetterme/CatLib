/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-18 14:05:34 +08:00
-/
module

public import CatLib.CategoryTheory.Monoidal.Polyad.Quotient

/-! # Lifting one arrow of an exact polyad -/

@[expose] public section
noncomputable section
namespace CatLib.Polyad
open CategoryTheory Limits MonoidalCategory
set_option backward.isDefEq.respectTransparency false
universe u v w r
variable {D : Type u} [Category.{v} D] {C : D → Type w} [∀ i, Category.{r} (C i)]
    (T : Polyad C) {i j k l : D}

@[reassoc] theorem mul_nat (a : j ⟶ i) (b : k ⟶ j) {c : k ⟶ i} (p : b ≫ a = c)
    {X Y : C k} (f : X ⟶ Y) :
    (T.F a).map ((T.F b).map f) ≫ (T.mul a b p).app Y =
      (T.mul a b p).app X ≫ (T.F c).map f :=
  (T.mul a b p).naturality f

@[reassoc] theorem unit_nat {X Y : C i} (f : X ⟶ Y) :
    f ≫ (T.unit i).app Y = (T.unit i).app X ≫ (T.F (𝟙 i)).map f :=
  (T.unit i).naturality f

@[reassoc] theorem fiber_comm {X Y : T.Fiber i} (f : X ⟶ Y) :
    (T.F (𝟙 i)).map f.f ≫ Y.a = X.a ≫ f.f := f.h

@[reassoc] theorem fiber_unit (X : T.Fiber i) :
    (T.unit i).app X.A ≫ X.a = 𝟙 _ := X.unit

@[reassoc] theorem fiber_assoc (X : T.Fiber i) :
    (T.src (𝟙 i)).app X.A ≫ X.a = (T.F (𝟙 i)).map X.a ≫ X.a := X.assoc

variable (a : j ⟶ i) (X : T.Fiber j)

instance pair : IsReflexivePair ((T.src a).app X.A) ((T.F a).map X.a) :=
  IsReflexivePair.mk' ((T.F a).map ((T.unit j).app X.A)) (T.right a X.A)
    (by erw [← Functor.map_comp,T.fiber_unit,CategoryTheory.Functor.map_id])

variable [T.Exact]
attribute [local instance] Exact.preserves

def carrier : C i :=
  letI := Exact.has (T := T) i
  coequalizer ((T.src a).app X.A) ((T.F a).map X.a)

def π : (T.F a).obj X.A ⟶ T.carrier a X :=
  letI := Exact.has (T := T) i
  coequalizer.π ((T.src a).app X.A) ((T.F a).map X.a)

theorem presentation :
    ReflexiveQuotient ((T.src a).app X.A) ((T.F a).map X.a) (T.π a X) :=
  letI := Exact.has (T := T) i
  .chosen _ _

instance epi_π : Epi (T.π a X) := (T.presentation a X).epi

instance epi_map_π (b : i ⟶ k) : Epi ((T.F b).map (T.π a X)) :=
  ((T.presentation a X).map (T.F b)).epi

instance epi_map_map_π (b : i ⟶ k) (c : k ⟶ l) :
    Epi ((T.F c).map ((T.F b).map (T.π a X))) :=
  (((T.presentation a X).map (T.F b)).map (T.F c)).epi

@[reassoc] theorem balance :
    (T.src a).app X.A ≫ T.π a X = (T.F a).map X.a ≫ T.π a X :=
  (T.presentation a X).condition

def action : (T.F (𝟙 i)).obj (T.carrier a X) ⟶ T.carrier a X :=
  ((T.presentation a X).map (T.F (𝟙 i))).desc ((T.tgt a).app X.A ≫ T.π a X) (by
    unfold src tgt
    rw [T.assoc_assoc _ _ _ (Category.comp_id a) (Category.id_comp a)
      (Category.comp_id a) (Category.id_comp a), T.mul_nat_assoc]
    rw [T.balance])

@[reassoc] theorem action_π :
    (T.F (𝟙 i)).map (T.π a X) ≫ T.action a X = (T.tgt a).app X.A ≫ T.π a X :=
  ReflexiveQuotient.fac ..

def object : T.Fiber i where
  A := T.carrier a X
  a := T.action a X
  unit := by
    change (T.unit i).app _ ≫ T.action a X = _
    apply (cancel_epi (T.π a X)).mp
    erw [T.unit_nat_assoc,T.action_π,← Category.assoc,T.left,Category.id_comp,Category.comp_id]
  assoc := by
    change (T.src (𝟙 i)).app _ ≫ T.action a X =
      (T.F (𝟙 i)).map (T.action a X) ≫ T.action a X
    apply (cancel_epi ((T.F (𝟙 i)).map ((T.F (𝟙 i)).map (T.π a X)))).mp
    unfold src
    rw [T.mul_nat_assoc,T.action_π,← Category.assoc _ ((T.F _).map (T.action a X)),
      ← Functor.map_comp,T.action_π,Functor.map_comp,Category.assoc,T.action_π]
    unfold tgt
    rw [T.assoc_assoc _ _ _ (Category.id_comp _) (Category.comp_id a)
      (Category.comp_id a) (Category.comp_id a)]

variable {X} {Y : T.Fiber j} (f : X ⟶ Y)

def onMap : T.carrier a X ⟶ T.carrier a Y :=
  (T.presentation a X).desc ((T.F a).map f.f ≫ T.π a Y) (by
    rw [← Category.assoc _ ((T.F a).map f.f),← Category.assoc _ ((T.F a).map f.f),
      ← Functor.map_comp,← T.fiber_comm,Functor.map_comp,Category.assoc,Category.assoc,
      ← T.balance]
    unfold src
    rw [T.mul_nat_assoc])

@[reassoc] theorem π_onMap :
    T.π a X ≫ T.onMap a f = (T.F a).map f.f ≫ T.π a Y := ReflexiveQuotient.fac ..

def arrow : T.Fiber j ⥤ T.Fiber i where
  obj X := T.object a X
  map {X Y} f := ⟨T.onMap a f,by
    change (T.F (𝟙 i)).map (T.onMap a f) ≫ T.action a Y = T.action a X ≫ T.onMap a f
    apply (cancel_epi ((T.F (𝟙 i)).map (T.π a X))).mp
    rw [← Category.assoc,← Functor.map_comp,T.π_onMap,Functor.map_comp,
      Category.assoc,T.action_π,T.action_π_assoc,T.π_onMap]
    unfold tgt
    rw [T.mul_nat_assoc]⟩
  map_id X := by
    apply Monad.Algebra.Hom.ext
    change T.onMap a (𝟙 X) = 𝟙 _
    apply (cancel_epi (T.π a X)).mp
    rw [T.π_onMap,Monad.Algebra.id_f,CategoryTheory.Functor.map_id,Category.id_comp,Category.comp_id]
  map_comp {X Y Z} f g := by
    apply Monad.Algebra.Hom.ext
    change T.onMap a (f ≫ g) = T.onMap a f ≫ T.onMap a g
    apply (cancel_epi (T.π a X)).mp
    rw [T.π_onMap,T.π_onMap_assoc,T.π_onMap,Monad.Algebra.comp_f,Functor.map_comp,Category.assoc]

end CatLib.Polyad
