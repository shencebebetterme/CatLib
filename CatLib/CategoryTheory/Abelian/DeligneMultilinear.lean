/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-12 02:03:00 +08:00
-/
module

public import CatLib.CategoryTheory.Abelian.DeligneFunctor
public import Mathlib.CategoryTheory.Functor.CurryingThree

/-! # Testing and extending natural transformations on exterior products

The universal property of one Deligne product can be applied in each
variable separately. This lets an isomorphism of bilinear functors be
constructed on exterior pairs and coherence laws tested on exterior triples.
-/

@[expose] public section
noncomputable section
namespace CatLib.DeligneTensorProduct
open CategoryTheory CategoryTheory.Functor
set_option backward.isDefEq.respectTransparency false
universe u v
variable {k : Type*} [Field k]
    {C D P : Type*} [Category* C] [Category* D] [Category* P]
    [Abelian C] [Abelian D] [Abelian P] [Linear k C] [Linear k D] [Linear k P]
    {A : Type u} [Category.{v} A] [Abelian A] [Linear k A]
    (T : DeligneTensorProduct.{v,u} k C D P)

local notation "J" => T.tensor.obj
local notation "rex" => rightExactLinear k P A

/-- Transformations between right exact linear functors are determined on exterior objects. -/
theorem hom_ext {F G : P ⥤ A} (hF : rex F) (hG : rex G) {a b : F ⟶ G}
    (eq : ∀ x, a.app ((J).obj x) = b.app ((J).obj x)) : a = b := by
  obtain ⟨_, _, unique⟩ := T.existsUnique_natTrans (G := ⟨F,hF⟩) (H := ⟨G,hG⟩) (whiskerLeft (J) a)
  exact (unique a rfl).trans (unique b (NatTrans.ext (funext fun x => (eq x).symm))).symm

/-- Extend a transformation on the exterior products. -/
def extendHom {F G : P ⥤ A} (hF : rex F) (hG : rex G) (a : (J) ⋙ F ⟶ (J) ⋙ G) : F ⟶ G :=
  (T.existsUnique_natTrans (G := ⟨F,hF⟩) (H := ⟨G,hG⟩) a).exists.choose

@[simp] theorem extendHom_app {F G : P ⥤ A} (hF : rex F) (hG : rex G)
    (a : (J) ⋙ F ⟶ (J) ⋙ G) (x : C × D) :
    (T.extendHom hF hG a).app ((J).obj x) = a.app x :=
  NatTrans.congr_app (T.existsUnique_natTrans (G := ⟨F,hF⟩) (H := ⟨G,hG⟩) a).exists.choose_spec x

/-- A curried bifunctor is separately right exact and linear. -/
def IsRightExactBilinear (F : P ⥤ P ⥤ A) : Prop :=
  (∀ x, rex (F.obj x)) ∧ (∀ y, rex (F.flip.obj y))

/-- Restrict both arguments to exterior products. -/
abbrev restrict₂ (F : P ⥤ P ⥤ A) :=
  (((whiskeringLeft₂ A).obj (J)).obj (J)).obj F

variable {F G : P ⥤ P ⥤ A} (hF : IsRightExactBilinear (k := k) F) (hG : IsRightExactBilinear (k := k) G)

/-- Extend in the second variable with the first input exterior. -/
def extendSecond (a : T.restrict₂ F ⟶ T.restrict₂ G) (x : C × D) :
    F.obj ((J).obj x) ⟶ G.obj ((J).obj x) := T.extendHom (hF.1 _) (hG.1 _) (a.app x)

include hF hG in
theorem extendSecond_natural (a : T.restrict₂ F ⟶ T.restrict₂ G) {x x' : C × D} (f : x ⟶ x') :
    F.map ((J).map f) ≫ T.extendSecond hF hG a x' =
      T.extendSecond hF hG a x ≫ G.map ((J).map f) := by
  apply T.hom_ext (hF.1 _) (hG.1 _)
  intro y
  simp only [NatTrans.comp_app, extendSecond, extendHom_app]
  exact NatTrans.congr_app (a.naturality f) y

/-- Extend in the first variable after extending in the second. -/
def extendFirst (a : T.restrict₂ F ⟶ T.restrict₂ G) (y : P) : F.flip.obj y ⟶ G.flip.obj y :=
  T.extendHom (hF.2 y) (hG.2 y) {
    app x := (T.extendSecond hF hG a x).app y
    naturality _ _ f := NatTrans.congr_app (T.extendSecond_natural hF hG a f) y }

include hF hG in
theorem extendFirst_natural (a : T.restrict₂ F ⟶ T.restrict₂ G) {y y' : P} (f : y ⟶ y') :
    F.flip.map f ≫ T.extendFirst hF hG a y' = T.extendFirst hF hG a y ≫ G.flip.map f := by
  apply T.hom_ext (hF.2 _) (hG.2 _)
  intro x
  simp only [NatTrans.comp_app, extendFirst, extendHom_app]
  exact (T.extendSecond hF hG a x).naturality f

include hF hG in
/-- Extending in both variables gives a transformation of bifunctors. -/
def extend₂Hom (a : T.restrict₂ F ⟶ T.restrict₂ G) : F ⟶ G where
  app x := {
    app y := (T.extendFirst hF hG a y).app x
    naturality _ _ f := NatTrans.congr_app (T.extendFirst_natural hF hG a f) x }
  naturality _ _ f := NatTrans.ext (funext fun y => (T.extendFirst hF hG a y).naturality f)

@[simp] theorem extend₂Hom_app_app (a : T.restrict₂ F ⟶ T.restrict₂ G) (x y : C × D) :
    ((T.extend₂Hom hF hG a).app ((J).obj x)).app ((J).obj y) = (a.app x).app y := by
  change (T.extendFirst hF hG a ((J).obj y)).app ((J).obj x) = _
  simp [extendFirst, extendSecond]

/-- A family of objects detects transformations of right exact linear functors.
Both ordinary and balanced exterior products have this property. -/
abbrev DetectsTransformations (k : Type*) [Field k] (A : Type*) [Category* A]
    [Abelian A] [Linear k A] {P X : Type*} [Category* P] [Abelian P] [Linear k P]
    (u : X → P) : Prop :=
  ∀ {F G : P ⥤ A}, rightExactLinear k P A F → rightExactLinear k P A G →
    ∀ {a b : F ⟶ G}, (∀ x, a.app (u x) = b.app (u x)) → a = b

section Detection
variable {X : Type*} {u : X → P} (test : DetectsTransformations k A u)
include test

include hF hG in
theorem hom₂_ext_of_detects {a b : F ⟶ G}
    (eq : ∀ x y, (a.app (u x)).app (u y) = (b.app (u x)).app (u y)) : a = b := by
  apply NatTrans.ext
  funext x
  apply test (hF.1 x) (hG.1 x)
  intro y
  let e := (evaluation P A).obj (u y)
  have h : whiskerRight a e = whiskerRight b e := test (hF.2 _) (hG.2 _) (fun z => eq z y)
  exact NatTrans.congr_app h x

/-- A transformation of trifunctors is determined on exterior triples if its
source and target are right exact and linear separately. -/
theorem hom₃_ext_of_detects {S U : P ⥤ P ⥤ P ⥤ A}
    (sb : ∀ x, IsRightExactBilinear (k := k) (S.obj x))
    (ub : ∀ x, IsRightExactBilinear (k := k) (U.obj x))
    (sl : ∀ y z, rex ((S ⋙ (evaluation P (P ⥤ A)).obj y) ⋙ (evaluation P A).obj z))
    (ul : ∀ y z, rex ((U ⋙ (evaluation P (P ⥤ A)).obj y) ⋙ (evaluation P A).obj z))
    {a b : S ⟶ U} (eq : ∀ x y z,
      (((a.app (u x)).app (u y)).app (u z)) =
      (((b.app (u x)).app (u y)).app (u z))) : a = b := by
  apply NatTrans.ext
  funext x
  apply hom₂_ext_of_detects (sb x) (ub x) test
  intro y z
  let v := (evaluation P (P ⥤ A)).obj (u y)
  let w := (evaluation P A).obj (u z)
  have h : whiskerRight (whiskerRight a v) w = whiskerRight (whiskerRight b v) w :=
    test (sl _ _) (ul _ _) (fun t => eq t y z)
  exact NatTrans.congr_app h x

end Detection

include hF hG in
theorem hom₂_ext {a b : F ⟶ G}
    (eq : ∀ x y, (a.app ((J).obj x)).app ((J).obj y) = (b.app ((J).obj x)).app ((J).obj y)) : a = b :=
  hom₂_ext_of_detects hF hG T.hom_ext eq

include hF hG in
/-- An isomorphism on exterior pairs uniquely determines an isomorphism on all pairs. -/
def extend₂Iso (a : T.restrict₂ F ≅ T.restrict₂ G) : F ≅ G where
  hom := T.extend₂Hom hF hG a.hom
  inv := T.extend₂Hom hG hF a.inv
  hom_inv_id := T.hom₂_ext hF hF (fun x y => by simp)
  inv_hom_id := T.hom₂_ext hG hG (fun x y => by simp)

/-- A transformation of trifunctors is determined on exterior triples if its
source and target are right exact and linear separately. -/
theorem hom₃_ext {S U : P ⥤ P ⥤ P ⥤ A}
    (sb : ∀ x, IsRightExactBilinear (k := k) (S.obj x))
    (ub : ∀ x, IsRightExactBilinear (k := k) (U.obj x))
    (sl : ∀ y z, rex ((S ⋙ (evaluation P (P ⥤ A)).obj y) ⋙ (evaluation P A).obj z))
    (ul : ∀ y z, rex ((U ⋙ (evaluation P (P ⥤ A)).obj y) ⋙ (evaluation P A).obj z))
    {a b : S ⟶ U} (eq : ∀ x y z,
      (((a.app ((J).obj x)).app ((J).obj y)).app ((J).obj z)) =
      (((b.app ((J).obj x)).app ((J).obj y)).app ((J).obj z))) : a = b :=
  hom₃_ext_of_detects T.hom_ext sb ub sl ul eq

end CatLib.DeligneTensorProduct
