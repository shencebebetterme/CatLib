/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-18 14:07:20 +08:00
-/
module

public import CatLib.CategoryTheory.Monoidal.Polyad.Multiplication

/-! # The lift of a polyad and its invertible unit -/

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

def insert (X : T.Fiber i) : X ⟶ (T.arrow (𝟙 i)).obj X where
  f := (T.unit i).app X.A ≫ T.π (𝟙 i) X
  h := by
    change (T.F (𝟙 i)).map _ ≫ ((T.arrow (𝟙 i)).obj X).a = _
    erw [Functor.map_comp,Category.assoc,T.map_π_act,← Category.assoc,T.right,
      T.unit_nat_assoc,← T.balance,← Category.assoc,T.left]
    simp
    exact (Category.id_comp _).symm

@[reassoc] theorem π_insert (X : T.Fiber i) :
    X.a ≫ (T.insert X).f = T.π (𝟙 i) X := by
  change X.a ≫ (T.unit i).app X.A ≫ T.π (𝟙 i) X = _
  erw [T.unit_nat_assoc,← T.balance,← Category.assoc,T.left,Category.id_comp]

instance insert_iso (X : T.Fiber i) : IsIso (T.insert X) := by
  let r := T.descend (𝟙 i) X X X.a (T.fiber_assoc X) (T.fiber_assoc X).symm
  have fac : T.π (𝟙 i) X ≫ r.f = X.a := T.π_descend ..
  refine ⟨r,Monad.Algebra.Hom.ext ?_,Monad.Algebra.Hom.ext ?_⟩
  · change ((T.unit i).app X.A ≫ T.π (𝟙 i) X) ≫ r.f = 𝟙 _
    rw [Category.assoc,fac,T.fiber_unit]
  · apply (cancel_epi (T.π (𝟙 i) X)).mp
    erw [Monad.Algebra.comp_f,← Category.assoc,fac,T.π_insert,Monad.Algebra.id_f,Category.comp_id]

def liftUnit (i : D) : 𝟭 _ ⟶ T.arrow (𝟙 i) where
  app X := T.insert X
  naturality {X Y} f := by
    apply Monad.Algebra.Hom.ext
    change f.f ≫ (T.unit i).app Y.A ≫ T.π (𝟙 i) Y =
      ((T.unit i).app X.A ≫ T.π (𝟙 i) X) ≫ ((T.arrow (𝟙 i)).map f).f
    rw [T.unit_nat_assoc,Category.assoc,T.π_map]

theorem lift_left (a : j ⟶ i) (X : T.Fiber j) :
    T.insert ((T.arrow a).obj X) ≫ T.compose (𝟙 i) a (Category.comp_id _) X = 𝟙 _ := by
  apply Monad.Algebra.Hom.ext
  apply (cancel_epi (T.π a X)).mp
  change T.π a X ≫ ((T.unit i).app (T.carrier a X) ≫ T.π (𝟙 i) ((T.arrow a).obj X)) ≫
    (T.compose (𝟙 i) a (Category.comp_id _) X).f = T.π a X ≫ 𝟙 _
  erw [Category.assoc ((T.unit i).app (T.carrier a X)) (T.π (𝟙 i) ((T.arrow a).obj X)),T.unit_nat_assoc,T.π_compose,T.partial_fac,← Category.assoc,T.left,
    Category.id_comp,Category.comp_id]

theorem lift_right (a : j ⟶ i) (X : T.Fiber j) :
    (T.arrow a).map (T.insert X) ≫ T.compose a (𝟙 j) (Category.id_comp _) X = 𝟙 _ := by
  apply Monad.Algebra.Hom.ext
  apply (cancel_epi (T.π a X)).mp
  erw [Monad.Algebra.comp_f,T.π_map_assoc,T.π_compose]
  change (T.F a).map ((T.unit j).app X.A ≫ T.π (𝟙 j) X) ≫ _ = T.π a X ≫ 𝟙 _
  erw [Functor.map_comp,Category.assoc,T.partial_fac,← Category.assoc,T.right,
    Category.id_comp,Category.comp_id]

theorem lift_assoc (a : j ⟶ i) (b : k ⟶ j) (c : l ⟶ k)
    {ab : k ⟶ i} {bc : l ⟶ j} {abc : l ⟶ i}
    (p : b ≫ a = ab) (q : c ≫ b = bc) (s : bc ≫ a = abc) (t : c ≫ ab = abc)
    (X : T.Fiber l) :
    (T.arrow a).map (T.compose b c q X) ≫ T.compose a bc s X =
      T.compose a b p ((T.arrow c).obj X) ≫ T.compose ab c t X := by
  apply T.compose_ext a b ((T.arrow c).obj X)
  apply (cancel_epi ((T.F a).map ((T.F b).map (T.π c X)))).mp
  simp only [Monad.Algebra.comp_f]
  erw [T.π_map_assoc,T.π_compose,T.π_compose_assoc,T.partial_fac_assoc,
    T.π_compose,T.mul_nat_assoc,T.partial_fac]
  erw [← Category.assoc ((T.F a).map (T.π b _)),← Functor.map_comp,T.π_compose,
    ← Category.assoc,← Functor.map_comp,T.partial_fac,Functor.map_comp,Category.assoc,
    T.partial_fac,T.assoc_assoc a b c p q s t]

/-- Proposition 2.10. The lifted polyad on the identity algebras. -/
def lift : Polyad T.Fiber where
  F a := T.arrow a
  unit := T.liftUnit
  mul a b _ p := T.multiplication a b p
  left a := T.lift_left a
  right a := T.lift_right a
  assoc a b c _ _ _ p q s t := T.lift_assoc a b c p q s t

instance lift_unit (i : D) (X : T.Fiber i) : IsIso ((T.lift.unit i).app X) :=
  T.insert_iso X

end CatLib.Polyad
