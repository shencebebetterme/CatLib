/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-27 17:01:27 +08:00
-/
module

public import CatLib.FusionCategory.Grading.PicardProductPullback
public import CatLib.FusionCategory.Grading.ProductUnitTranslations

/-!
# Left lineators of equivalences on the tagged sum

A balanced product comparison lifts its left lineators to homogeneous
objects. The comparison of tensorators here is oplax, as on the pieces.
-/

@[expose] public section
noncomputable section
namespace CatLib.PicardMultiplication
open CategoryTheory MonoidalCategory MonoidalLeftAction Functor.LaxLeftLinear Functor.LeftLinear
open scoped MonoidalLeftAction
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1300000
set_option maxRecDepth 4600
set_option synthInstance.maxSize 4096
universe u
variable {k G : Type u} [Field k] [Group G]
    {B : Type (u+1)} [Category.{u} B] [FusionCategory k B]
    (P : PicardMultiplication k G B)

@[reassoc] theorem leftActMap_natural {T S : B} (f : T ⟶ S) {x y : P.Homogeneous} (g : x ⟶ y) :
    P.leftActMap f x ≫ (P.translateLeft S).map g =
      (P.translateLeft T).map g ≫ P.leftActMap f y := by
  induction g using OrthogonalSum.hom_induction with
  | zero => rw [Functor.map_zero,Functor.map_zero,Limits.zero_comp,Limits.comp_zero]
  | @single i x y g =>
    rw [P.translateLeft_tag,P.translateLeft_tag]
    exact ((P.tag i).map_comp _ _).symm.trans
      ((congrArg (P.tag i).map (action_exchange f g).symm).trans ((P.tag i).map_comp _ _))

@[reassoc] theorem leftActComp_natural (T S : B) {x y : P.Homogeneous} (f : x ⟶ y) :
    (P.translateLeft T).map ((P.translateLeft S).map f) ≫ P.leftActComp T S y =
      P.leftActComp T S x ≫ (P.translateLeft (T ⊗ S)).map f := by
  induction f using OrthogonalSum.hom_induction with
  | zero => rw [Functor.map_zero,Functor.map_zero,Functor.map_zero,Limits.zero_comp,Limits.comp_zero]
  | @single i x y g =>
    simp only [P.translateLeft_tag]
    have h : T ⊴ₗ S ⊴ₗ g ≫ (αₗ T S y).inv = (αₗ T S x).inv ≫ (T ⊗ S) ⊴ₗ g := by simp
    exact ((P.tag i).map_comp _ _).symm.trans
      ((congrArg (P.tag i).map h).trans ((P.tag i).map_comp _ _))

namespace ProductIso
variable {P} {Q : PicardMultiplication k G B} (j : P.ProductIso Q)

instance (g : G) : (j.toProductMap.F g).IsEquivalence :=
  inferInstanceAs (j.J g).toEquivalence.functor.IsEquivalence

def act (T : B) (x : P.Homogeneous) :
    (Q.translateLeft T).obj (j.total.obj x) ≅ j.total.obj ((P.translateLeft T).obj x) :=
  (Q.tag x.degree).mapIso (μₗIso (j.J x.degree).functor.toFunctor T x.obj)

@[reassoc] theorem act_left {T S : B} (f : T ⟶ S) (x : P.Homogeneous) :
    Q.leftActMap f (j.total.obj x) ≫ (j.act S x).hom =
      (j.act T x).hom ≫ j.total.map (P.leftActMap f x) := by
  obtain ⟨i,x⟩ := x
  have h := congrArg (Q.tag i).map (μₗ_naturality_left (j.J i).functor.toFunctor f x)
  simp only [Functor.map_comp] at h
  unfold leftActMap
  rw [j.total_map]
  exact h

@[reassoc] theorem act_right (T : B) {x y : P.Homogeneous} (g : x ⟶ y) :
    (Q.translateLeft T).map (j.total.map g) ≫ (j.act T y).hom =
      (j.act T x).hom ≫ j.total.map ((P.translateLeft T).map g) := by
  induction g using OrthogonalSum.hom_induction with
  | zero => rw [Functor.map_zero,Functor.map_zero,Functor.map_zero,Functor.map_zero,
      Limits.zero_comp,Limits.comp_zero]
  | @single i x y g =>
    have h := congrArg (Q.tag i).map (μₗ_naturality_right (j.J i).functor.toFunctor T g)
    simp only [Functor.map_comp] at h
    rw [P.translateLeft_tag,j.total_map,j.total_map,Q.translateLeft_tag]
    exact h

@[reassoc] theorem act_assoc (T S : B) (x : P.Homogeneous) :
    (Q.translateLeft T).map (j.act S x).hom ≫
      (j.act T ((P.translateLeft S).obj x)).hom ≫ j.total.map (P.leftActComp T S x) =
    Q.leftActComp T S (j.total.obj x) ≫ (j.act (T ⊗ S) x).hom := by
  obtain ⟨i,x⟩ := x
  have h := congrArg (Q.tag i).map (μₗ_associativity_inv (j.J i).functor.toFunctor T S x)
  simp only [Functor.map_comp] at h
  unfold leftActComp
  rw [j.total_map]
  exact h

@[reassoc] theorem act_product (T : B) (x y : P.Homogeneous) :
    (j.act T (P.products.obj x y)).hom ≫ j.total.map (P.leftMove T x y) ≫
      (j.tensorator ((P.translateLeft T).obj x) y).hom =
    (Q.translateLeft T).map (j.tensorator x y).hom ≫ Q.leftMove T (j.total.obj x) (j.total.obj y) ≫
      Q.products.map (j.act T x).hom (𝟙 (j.total.obj y)) := by
  obtain ⟨i,x⟩ := x
  obtain ⟨l,y⟩ := y
  have h := congrArg (Q.tag (i*l)).map ((j.change i l).left T x y)
  simp only [Functor.map_comp] at h
  unfold leftMove
  rw [j.total_map]
  let f := μₗ (j.J i).functor.toFunctor T x
  let z := (j.F l).obj y
  have w := Q.products.map_single (i := i) (j := l) f (𝟙 z)
  erw [(Q.tag l).map_id] at w
  erw [w]
  exact h

end ProductIso
end CatLib.PicardMultiplication
