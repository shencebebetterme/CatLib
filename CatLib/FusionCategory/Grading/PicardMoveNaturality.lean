/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-11 14:51:28 +08:00
-/
module

public import CatLib.FusionCategory.Grading.PicardTranslations

/-! # Naturality and reindexing for translations on homogeneous objects

The original lineator and balancing naturality equations hold on the
orthogonal sum. Relabelling an output degree by `g*h = t` commutes with
all three comparisons.
-/

@[expose] public section
noncomputable section
namespace CatLib.PicardMultiplication
open CategoryTheory MonoidalCategory Limits OrthogonalSum
open scoped MonoidalLeftAction MonoidalRightAction CategoryTheory.Prod
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000
universe u
variable {k G : Type u} [Field k] [Group G] {B : Type (u+1)} [Category.{u} B]
    [FusionCategory k B] (P : PicardMultiplication k G B)
variable (a : P.Reassociation) (T : B)
local notation "tensorA" => OrthogonalSum.Products.Comparisons.reassociation (P.comparisons a)
local notation "tagged" g:max x:max => Functor.obj (P.tag g) x

theorem leftMove_first {X X' : P.Homogeneous} (f : X ⟶ X') (Y : P.Homogeneous) :
    P.leftMove T X Y ≫ (tensorA).right ((P.translateLeft T).map f) Y =
      (P.translateLeft T).map ((tensorA).right f Y) ≫ P.leftMove T X' Y := by
  induction f using OrthogonalSum.hom_induction with
  | zero X Y' =>
    simp only [Functor.map_zero, TensorReassociation.right,
      (P.homogeneousGrading a).map_zero_left, comp_zero, zero_comp]
  | @single g x y f =>
    obtain ⟨h,z⟩ := Y
    let V := P.product g h
    let := V.outer.leftLinear z
    erw [P.translateLeft_tag, P.tag_right a (T ⊴ₗ f) z, P.tag_right a f z, P.translateLeft_tag]
    have e := (Functor.LaxLeftLinear.μₗ_naturality_right (V.tensor.obj.first z) T f).symm
    exact ((P.tag _).map_comp _ _).symm.trans
      ((congrArg (P.tag (g*h)).map e).trans ((P.tag _).map_comp _ _))

theorem leftMove_second (X : P.Homogeneous) {Y Y' : P.Homogeneous} (g : Y ⟶ Y') :
    P.leftMove T X Y ≫ (tensorA).left ((P.translateLeft T).obj X) g =
      (P.translateLeft T).map ((tensorA).left X g) ≫ P.leftMove T X Y' := by
  induction g using OrthogonalSum.hom_induction with
  | zero Y Y' =>
    simp only [TensorReassociation.left, (P.homogeneousGrading a).map_zero_right,
      Functor.map_zero, comp_zero, zero_comp]
  | @single h y z f =>
    obtain ⟨g,x⟩ := X
    erw [P.tag_left a (T ⊙ₗ x) f, P.tag_left a x f, P.translateLeft_tag]
    have e := ((P.product g h).outer.left_naturality T x f).symm
    exact ((P.tag _).map_comp _ _).symm.trans
      ((congrArg (P.tag (g*h)).map e).trans ((P.tag _).map_comp _ _))

theorem balanceMove_first {X X' : P.Homogeneous} (f : X ⟶ X') (Y : P.Homogeneous) :
    P.balanceMove T X Y ≫ (tensorA).right f ((P.translateLeft T).obj Y) =
      (tensorA).right ((P.translateRight T).map f) Y ≫ P.balanceMove T X' Y := by
  induction f using OrthogonalSum.hom_induction with
  | zero X X' =>
    simp only [Functor.map_zero, TensorReassociation.right,
      (P.homogeneousGrading a).map_zero_left, comp_zero, zero_comp]
  | @single g x y f =>
    obtain ⟨h,z⟩ := Y
    erw [P.translateRight_tag, P.tag_right a f (T ⊙ₗ z), P.tag_right a (f ⊵ᵣ T) z]
    have e := (P.product g h).tensor.obj.balance_first f T z
    exact ((P.tag _).map_comp _ _).symm.trans
      ((congrArg (P.tag (g*h)).map e).trans ((P.tag _).map_comp _ _))

theorem balanceMove_second (X : P.Homogeneous) {Y Y' : P.Homogeneous} (g : Y ⟶ Y') :
    P.balanceMove T X Y ≫ (tensorA).left X ((P.translateLeft T).map g) =
      (tensorA).left ((P.translateRight T).obj X) g ≫ P.balanceMove T X Y' := by
  induction g using OrthogonalSum.hom_induction with
  | zero Y Y' =>
    simp only [Functor.map_zero, TensorReassociation.left,
      (P.homogeneousGrading a).map_zero_right, comp_zero, zero_comp]
  | @single h y z f =>
    obtain ⟨g,x⟩ := X
    erw [P.translateLeft_tag, P.tag_left a x (T ⊴ₗ f), P.tag_left a (x ⊙ᵣ T) f]
    have e := ((P.product g h).tensor.obj.balance_second x T f).symm
    exact ((P.tag _).map_comp _ _).symm.trans
      ((congrArg (P.tag (g*h)).map e).trans ((P.tag _).map_comp _ _))

variable {g h t : G} (e : g*h = t)

@[reassoc] theorem leftMove_relabel (x : (P.piece g).carrier) (y : (P.piece h).carrier) :
    P.leftMove T (tagged g x) (tagged h y) ≫ (P.tagProductIso e).hom.app (T ⊙ₗ x,y) =
      (P.translateLeft T).map ((P.tagProductIso e).hom.app (x,y)) ≫
        (P.tag t).map ((P.productTo e).outer.leftIso T x y).hom := by
  subst t
  simp only [tagProductIso, Iso.refl_hom, NatTrans.id_app]
  erw [(P.translateLeft T).map_id, Category.comp_id, Category.id_comp]
  rfl

@[reassoc] theorem rightMove_relabel (x : (P.piece g).carrier) (y : (P.piece h).carrier) :
    P.rightMove T (tagged g x) (tagged h y) ≫
      (P.translateRight T).map ((P.tagProductIso e).hom.app (x,y)) =
      (P.tagProductIso e).hom.app (x,y ⊙ᵣ T) ≫
        (P.tag t).map ((P.productTo e).outer.rightIso x y T).inv := by
  subst t
  simp only [tagProductIso, Iso.refl_hom, NatTrans.id_app, Category.id_comp]
  erw [(P.translateRight T).map_id, Category.comp_id]
  rfl

@[reassoc] theorem balanceMove_relabel (x : (P.piece g).carrier) (y : (P.piece h).carrier) :
    P.balanceMove T (tagged g x) (tagged h y) ≫ (P.tagProductIso e).hom.app (x,T ⊙ₗ y) =
      (P.tagProductIso e).hom.app (x ⊙ᵣ T,y) ≫
        (P.tag t).map ((P.productTo e).tensor.obj.balance x T y).hom := by
  subst t
  simp only [tagProductIso, Iso.refl_hom, NatTrans.id_app, Category.id_comp]
  erw [Category.comp_id]
  rfl

@[reassoc] theorem tag_right_relabel {x y : (P.piece g).carrier} (f : x ⟶ y)
    (z : (P.piece h).carrier) :
    (tensorA).right ((P.tag g).map f) (tagged h z) ≫ (P.tagProductIso e).hom.app (y,z) =
      (P.tagProductIso e).hom.app (x,z) ≫ (P.tag t).map (((P.productTo e).tensor.obj.first z).map f) := by
  rw [tag_right]
  exact (P.tagProductIso e).hom.naturality (f ×ₘ 𝟙 z)

end CatLib.PicardMultiplication
