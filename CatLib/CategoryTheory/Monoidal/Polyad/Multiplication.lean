/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-18 14:06:34 +08:00
-/
module

public import CatLib.CategoryTheory.Monoidal.Polyad.Arrow

/-! # Descending polyad multiplication to the lifted arrows -/

@[expose] public section
noncomputable section
namespace CatLib.Polyad
open CategoryTheory Limits MonoidalCategory
set_option backward.isDefEq.respectTransparency false
universe u v w r
variable {D : Type u} [Category.{v} D] {C : D → Type w} [∀ i, Category.{r} (C i)]
    (T : Polyad C) {i j k l : D}
variable [T.Exact]
attribute [local instance] Exact.preserves

variable (a : j ⟶ i) (b : k ⟶ j) {c : k ⟶ i} (p : b ≫ a = c)

@[reassoc] theorem π_map {X Y : T.Fiber j} (f : X ⟶ Y) :
    T.π a X ≫ ((T.arrow a).map f).f = (T.F a).map f.f ≫ T.π a Y :=
  T.π_onMap a f

@[reassoc] theorem map_π_act (X : T.Fiber j) :
    (T.F (𝟙 i)).map (T.π a X) ≫ ((T.arrow a).obj X).a = (T.tgt a).app X.A ≫ T.π a X :=
  T.action_π a X

/-- A balanced map which respects the target action descends. -/
def descend (X : T.Fiber j) (Y : T.Fiber i) (f : (T.F a).obj X.A ⟶ Y.A)
    (r : (T.src a).app X.A ≫ f = (T.F a).map X.a ≫ f)
    (s : (T.F (𝟙 i)).map f ≫ Y.a = (T.tgt a).app X.A ≫ f) :
    (T.arrow a).obj X ⟶ Y where
  f := (T.presentation a X).desc f r
  h := by
    change (T.F (𝟙 i)).map ((T.presentation a X).desc f r) ≫ Y.a =
      ((T.arrow a).obj X).a ≫ (T.presentation a X).desc f r
    apply (cancel_epi ((T.F (𝟙 i)).map (T.π a X))).mp
    rw [← Category.assoc,← Functor.map_comp,ReflexiveQuotient.fac,s,
      T.map_π_act_assoc,ReflexiveQuotient.fac]

@[reassoc] theorem π_descend (X : T.Fiber j) (Y : T.Fiber i) (f : (T.F a).obj X.A ⟶ Y.A)
    (r s) : T.π a X ≫ (T.descend a X Y f r s).f = f := (T.presentation a X).fac f r

variable (X : T.Fiber k)

/-- First balance at the source of b. -/
def partialMul (p : b ≫ a = c) (X : T.Fiber k) :
    (T.F a).obj (T.carrier b X) ⟶ T.carrier c X :=
  ((T.presentation b X).map (T.F a)).desc ((T.mul a b p).app X.A ≫ T.π c X) (by
    unfold src
    rw [T.assoc_assoc _ _ _ p (Category.id_comp b) p (Category.id_comp c),
      T.mul_nat_assoc,T.balance])

@[reassoc] theorem partial_fac :
    (T.F a).map (T.π b X) ≫ T.partialMul a b p X = (T.mul a b p).app X.A ≫ T.π c X :=
  ReflexiveQuotient.fac ..

/-- Then balance at the intermediate object. -/
def compose (p : b ≫ a = c) (X : T.Fiber k) :
    (T.arrow a).obj ((T.arrow b).obj X) ⟶ (T.arrow c).obj X :=
  T.descend a _ _ (T.partialMul a b p X) (by
    apply (cancel_epi ((T.F a).map ((T.F (𝟙 j)).map (T.π b X)))).mp
    unfold src
    erw [T.mul_nat_assoc,T.partial_fac,← Category.assoc _ ((T.F a).map ((T.arrow b).obj X).a),
      ← Functor.map_comp,T.map_π_act,Functor.map_comp,Category.assoc,T.partial_fac]
    unfold tgt
    rw [T.assoc_assoc _ _ _ (Category.id_comp a) (Category.comp_id b) p p]) (by
    apply (cancel_epi ((T.F (𝟙 i)).map ((T.F a).map (T.π b X)))).mp
    unfold tgt
    erw [← Category.assoc,← Functor.map_comp,T.partial_fac,Functor.map_comp,
      Category.assoc,T.map_π_act,T.mul_nat_assoc,T.partial_fac]
    unfold tgt
    rw [T.assoc_assoc _ _ _ (Category.comp_id a) p (Category.comp_id c) p])

@[reassoc] theorem π_compose :
    T.π a ((T.arrow b).obj X) ≫ (T.compose a b p X).f = T.partialMul a b p X :=
  T.π_descend ..

/-- Equality of maps out of the composite can be tested on unbalanced pairs. -/
theorem compose_ext {Y : T.Fiber i}
    {f g : (T.arrow a).obj ((T.arrow b).obj X) ⟶ Y}
    (h : (T.F a).map (T.π b X) ≫ T.π a ((T.arrow b).obj X) ≫ f.f =
      (T.F a).map (T.π b X) ≫ T.π a ((T.arrow b).obj X) ≫ g.f) : f = g :=
  Monad.Algebra.Hom.ext ((cancel_epi (T.π a _)).mp ((cancel_epi ((T.F a).map (T.π b X))).mp h))

def multiplication (p : b ≫ a = c) : T.arrow b ⋙ T.arrow a ⟶ T.arrow c where
  app X := T.compose a b p X
  naturality {X Y} f := by
    apply T.compose_ext a b X
    dsimp only [Functor.comp_map,Monad.Algebra.comp_f]
    erw [T.π_map_assoc,← Category.assoc,← Functor.map_comp,T.π_map,Functor.map_comp,
      T.π_compose,Category.assoc,T.partial_fac,T.π_compose_assoc,T.partial_fac_assoc,
      T.π_map,T.mul_nat_assoc]

end CatLib.Polyad
