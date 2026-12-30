/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-22 05:56:59 +08:00
-/
module

public import CatLib.FusionCategory.Fermionic.Zesting.Push

/-! # Zesting respects a change of marked model -/
@[expose] public section
noncomputable section
namespace CatLib.Fermionic.Zest
open TransportSquare (Commutes)
open CategoryTheory MonoidalCategory BraidedCategory Limits FusionCenter
open scoped Classical
attribute [local instance] Abelian.hasFiniteBiproducts
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000
open Functor.Monoidal Functor.LaxMonoidal
section
variable {C D : Type*} [Category* C] [Category* D] [MonoidalCategory C] [MonoidalCategory D]
  [BraidedCategory C] [BraidedCategory D] [Preadditive C] [Linear ℂ C]
  [MonoidalPreadditive C] [MonoidalLinear ℂ C] [Preadditive D] [Linear ℂ D]
  [MonoidalPreadditive D] [MonoidalLinear ℂ D]
variable {J : C ⥤ D} [J.Braided] [J.Linear ℂ] {f : C} {g : D}
variable (t : g ≅ J.obj f)
set_option linter.unusedSectionVars false

def liftAt (a b : Bool) (X Y : C) :=
  liftTensor t (Iso.refl (J.obj X)) (Iso.refl (J.obj Y)) a b

theorem liftAt_eq {X Y : C} {U V : D} (x : U ≅ J.obj X) (y : V ≅ J.obj Y) (a b : Bool) :
    (liftTensor t x y a b).hom = pair g a b x.hom y.hom ≫ (liftAt t a b X Y).hom := by
  cases a <;> cases b <;>
    simp [liftAt,TransportSquare.pair,liftTensor,pair,← Category.assoc,← id_tensorHom] <;> erw [Category.comp_id]

@[reassoc] theorem raw_assoc (a b c : Bool) (X Y Z : C) :
    pair g (a ^^ b) c (liftAt t a b X Y).hom (𝟙 (J.obj Z)) ≫
      (liftAt t (a ^^ b) c (tensor f a b X Y) Z).hom ≫
        J.map (assoc f (-printed) a b c X Y Z).hom =
    (assoc g (-printed) a b c (J.obj X) (J.obj Y) (J.obj Z)).hom ≫
      pair g a (b ^^ c) (𝟙 (J.obj X)) (liftAt t b c Y Z).hom ≫
        (liftAt t a (b ^^ c) X (tensor f b c Y Z)).hom := by
  have e := lift_assoc t (Iso.refl (J.obj X)) (Iso.refl (J.obj Y)) (Iso.refl (J.obj Z))
    (-printed) a b c
  unfold Commutes at e
  rw [liftAt_eq t (liftTensor ..),liftAt_eq t (Iso.refl _) (liftTensor ..),Category.assoc] at e
  exact e.symm

@[reassoc] theorem liftAt_pair (a b : Bool) {X Y X' Y' : C} (u : X ⟶ X') (v : Y ⟶ Y') :
    pair g a b (J.map u) (J.map v) ≫ (liftAt t a b X' Y').hom =
      (liftAt t a b X Y).hom ≫ J.map (pair f a b u v) :=
  lift_pair t (Iso.refl (J.obj X)) (Iso.refl (J.obj Y))
    (x' := Iso.refl (J.obj X')) (y' := Iso.refl (J.obj Y'))
    (l := u) (m := v) (u := J.map u) (v := J.map v)
    (by simp [Commutes]) (by simp [Commutes]) a b

end

variable {C D : Type 1} [Category.{0} C] [Category.{0} D]
  [BraidedFusionCategory ℂ C] [BraidedFusionCategory ℂ D] {f : C} {g : D}
  (hf : IsFermion f) (hg : IsFermion g) {J : C ⥤ D} [J.Braided] [J.Additive] [J.Linear ℂ]
  (t : g ≅ J.obj f)
set_option synthInstance.maxSize 4096

local notation "K" => push hf hg t

instance pushMonoidal : (K).Monoidal := Functor.CoreMonoidal.toMonoidal {
  εIso := Piece.iso (εIso J)
  μIso := pushTensor hf hg t
  μIso_hom_natural_left := fun l Y => by
    simpa only [(K).map_id,tensorHom_id] using push_natural hf hg t l (𝟙 Y)
  μIso_hom_natural_right := fun X m => by
    simpa only [(K).map_id,id_tensorHom] using push_natural hf hg t (𝟙 X) m
  associativity := fun X Y Z => by
    apply Piece.ext
    simp only [Piece.hom_comp,← tensorHom_id,← id_tensorHom]
    erw [Piece.on,Piece.on]
    exact raw_assoc t X.odd Y.odd Z.odd X.obj Y.obj Z.obj
  left_unitality := fun X => by
    apply Piece.ext
    simp only [Piece.hom_comp,← tensorHom_id]
    erw [Piece.on]
    have e := Functor.LaxMonoidal.left_unitality J X.obj
    rw [← tensorHom_id] at e
    obtain ⟨a,X,p⟩ := X
    dsimp only at e
    rw [← Category.id_comp (μ J (𝟙_ C) X),← id_tensorHom_id] at e
    cases a <;> exact e
  right_unitality := fun X => by
    apply Piece.ext
    simp only [Piece.hom_comp,← id_tensorHom]
    erw [Piece.on]
    have e := Functor.LaxMonoidal.right_unitality J X.obj
    rw [← id_tensorHom] at e
    obtain ⟨a,X,p⟩ := X
    dsimp only at e
    rw [← Category.id_comp (μ J X (𝟙_ C)),← id_tensorHom_id] at e
    cases a <;> exact e }

instance pushBraided : (K).Braided where
  braided X Y := Piece.ext (Eq.symm (lift_crossing t (Iso.refl (J.obj X.obj))
    (Iso.refl (J.obj Y.obj)) phase X.odd Y.odd))

end CatLib.Fermionic.Zest
