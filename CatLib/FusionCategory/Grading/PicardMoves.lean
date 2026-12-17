/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-11 14:53:09 +08:00
-/
module

public import CatLib.FusionCategory.Grading.PicardMoveNaturality
public import CatLib.TensorCategory.Extension.BalancedPentagon

/-! # Balanced reassociation on the homogeneous category

The four compatibility squares on each triple of bimodule products
give precisely the two outer-action and two inner-balancing squares
needed to move an acting object through the pentagon.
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

local infixr:70 " ⋆ " => P.products.obj

theorem tag_reassociate {g h l : G} (x : (P.piece g).carrier) (y : (P.piece h).carrier)
    (z : (P.piece l).carrier) :
    (tensorA).α (tagged g x) (tagged h y) (tagged l z) =
      (P.tagProductIso (mul_assoc g h l)).hom.app
        ((P.product g h).tensor.obj.toFunctor.obj (x,y),z) ≫
          (P.tag (g*(h*l))).map ((a g h l).hom.app (x,y,z)) := rfl

namespace CompatibleReassociation
variable {P a} (ha : P.CompatibleReassociation a)
include ha

theorem move_left (X Y Z : P.Homogeneous) :
    P.leftMove T (X ⋆ Y) Z ≫ (tensorA).right (P.leftMove T X Y) Z ≫
        (tensorA).α ((P.translateLeft T).obj X) Y Z =
      (P.translateLeft T).map ((tensorA).α X Y Z) ≫ P.leftMove T X (Y ⋆ Z) := by
  obtain ⟨g,x⟩ := X
  obtain ⟨h,y⟩ := Y
  obtain ⟨l,z⟩ := Z
  let e := mul_assoc g h l
  let f := ((P.product g h).outer.leftIso T x y).hom
  let m := (P.product g h).tensor.obj.toFunctor.obj (x,y)
  erw [P.tag_reassociate a (T ⊙ₗ x) y z, P.tag_reassociate a x y z, Functor.map_comp,
    P.tag_right_relabel_assoc a e f z, P.leftMove_relabel_assoc T e m z, Category.assoc,
    P.translateLeft_tag]
  apply congrArg (_ ≫ ·)
  have eq := congrArg (P.tag (g*(h*l))).map ((ha g h l).left T x y z)
  simp only [Functor.map_comp] at eq
  exact eq

theorem move_right (X Y Z : P.Homogeneous) :
    P.rightMove T (X ⋆ Y) Z ≫ (P.translateRight T).map ((tensorA).α X Y Z) =
      (tensorA).α X Y ((P.translateRight T).obj Z) ≫
        (tensorA).left X (P.rightMove T Y Z) ≫ P.rightMove T X (Y ⋆ Z) := by
  obtain ⟨g,x⟩ := X
  obtain ⟨h,y⟩ := Y
  obtain ⟨l,z⟩ := Z
  let e := mul_assoc g h l
  let V := (P.productTo e)
  let S := P.product g (h*l)
  let m := (P.product g h).tensor.obj.toFunctor.obj (x,y)
  let n := (P.product h l).tensor.obj.toFunctor.obj (y,z)
  let f := (P.product h l).outer.rightIso y z T
  let v := V.outer.rightIso m z T
  let s := S.outer.rightIso x n T
  have eq : v.inv ≫ ((a g h l).hom.app (x,y,z) ⊵ᵣ T) =
      (a g h l).hom.app (x,y,z ⊙ᵣ T) ≫ (S.tensor.obj.second x).map f.inv ≫ s.inv := by
    apply (cancel_epi v.hom).mp
    rw [v.hom_inv_id_assoc, ← Category.assoc v.hom]
    erw [(ha g h l).right T x y z]
    change _ = (_ ≫ s.hom ≫ (S.tensor.obj.second x).map f.hom) ≫
      (S.tensor.obj.second x).map f.inv ≫ s.inv
    rw [Category.assoc, Category.assoc, ← Category.assoc ((S.tensor.obj.second x).map f.hom),
      ← Functor.map_comp, f.hom_inv_id, (S.tensor.obj.second x).map_id, Category.id_comp,
      s.hom_inv_id, Category.comp_id]
  erw [P.tag_reassociate a x y z, P.tag_reassociate a x y (z ⊙ᵣ T), Functor.map_comp,
    P.rightMove_relabel_assoc T e m z, Category.assoc, P.translateRight_tag,
    P.tag_left a x f.inv]
  apply congrArg (_ ≫ ·)
  have t := congrArg (P.tag (g*(h*l))).map eq
  simp only [Functor.map_comp] at t
  exact t

theorem move_balance₁ (X Y Z : P.Homogeneous) :
    (tensorA).right (P.balanceMove T X Y) Z ≫ (tensorA).α X ((P.translateLeft T).obj Y) Z =
      (tensorA).α ((P.translateRight T).obj X) Y Z ≫
        P.balanceMove T X (Y ⋆ Z) ≫ (tensorA).left X (P.leftMove T Y Z) := by
  obtain ⟨g,x⟩ := X
  obtain ⟨h,y⟩ := Y
  obtain ⟨l,z⟩ := Z
  let e := mul_assoc g h l
  let f := ((P.product g h).tensor.obj.balance x T y).hom
  let r := ((P.product h l).outer.leftIso T y z).hom
  erw [P.tag_reassociate a x (T ⊙ₗ y) z, P.tag_reassociate a (x ⊙ᵣ T) y z,
    P.tag_right_relabel_assoc a e f z, Category.assoc, P.tag_left a x r]
  apply congrArg (_ ≫ ·)
  have eq := congrArg (P.tag (g*(h*l))).map ((ha g h l).balance₁ T x y z)
  simp only [Functor.map_comp] at eq
  exact eq

theorem move_balance₂ (X Y Z : P.Homogeneous) :
    (tensorA).right (P.rightMove T X Y) Z ≫ P.balanceMove T (X ⋆ Y) Z ≫
        (tensorA).α X Y ((P.translateLeft T).obj Z) =
      (tensorA).α X ((P.translateRight T).obj Y) Z ≫ (tensorA).left X (P.balanceMove T Y Z) := by
  obtain ⟨g,x⟩ := X
  obtain ⟨h,y⟩ := Y
  obtain ⟨l,z⟩ := Z
  let e := mul_assoc g h l
  let m := (P.product g h).tensor.obj.toFunctor.obj (x,y)
  let f := ((P.product g h).outer.rightIso x y T).inv
  let r := ((P.product h l).tensor.obj.balance y T z).hom
  erw [P.tag_reassociate a x y (T ⊙ₗ z), P.tag_reassociate a x (y ⊙ᵣ T) z,
    P.balanceMove_relabel_assoc T e m z, P.tag_right_relabel_assoc a e f z,
    Category.assoc, P.tag_left a x r]
  apply congrArg (_ ≫ ·)
  have eq := congrArg (P.tag (g*(h*l))).map ((ha g h l).balance₂ T x y z)
  simp only [Functor.map_comp] at eq
  exact eq

/-- All four squares on the orthogonal sum follow from the squares on triples. -/
def move : (tensorA).BalancedMove where
  L := P.translateLeft T
  R := P.translateRight T
  l := P.leftMove T
  r := P.rightMove T
  b := P.balanceMove T
  l_first := P.leftMove_first a T
  l_second := P.leftMove_second a T
  b_first := P.balanceMove_first a T
  b_second := P.balanceMove_second a T
  left := move_left T ha
  right := move_right T ha
  balance₁ := move_balance₁ T ha
  balance₂ := move_balance₂ T ha

end CompatibleReassociation
end CatLib.PicardMultiplication
