/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-11 14:49:49 +08:00
-/
module

public import CatLib.CategoryTheory.Linear.OrthogonalEndofunctor
public import CatLib.FusionCategory.Grading.PicardHomogeneous
public import CatLib.TensorCategory.Module.BalancedComposition

/-! # Left and right translation on the homogeneous category

For `T : B` the functors `L_T` and `R_T` act inside each tag by the original
bimodule actions. Their lineators and the middle balancing come directly
from the supplied universal products, prior to choosing an associator.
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

variable (T : B)

/-- Left translation in every original bimodule `M_g`. -/
def translateLeft : P.Homogeneous ⥤ P.Homogeneous :=
  letI (g : G) : PreservesFiniteColimits (MonoidalLeftAction.actionLeft (P.piece g).carrier T) :=
    ((P.piece g).leftBy T).1
  componentwise (D := fun g => (P.piece g).carrier)
    (fun g => MonoidalLeftAction.actionLeft (P.piece g).carrier T)

/-- Right translation in every original bimodule `M_g`. -/
def translateRight : P.Homogeneous ⥤ P.Homogeneous :=
  letI (g : G) : PreservesFiniteColimits (MonoidalRightAction.actionRight (P.piece g).carrier T) :=
    ((P.piece g).rightBy T).1
  componentwise (D := fun g => (P.piece g).carrier)
    (fun g => MonoidalRightAction.actionRight (P.piece g).carrier T)

instance : (P.translateLeft T).PreservesZeroMorphisms := by unfold translateLeft; infer_instance
instance : (P.translateRight T).PreservesZeroMorphisms := by unfold translateRight; infer_instance

theorem translateLeft_tag {g : G} {x y : (P.piece g).carrier} (f : x ⟶ y) :
    (P.translateLeft T).map ((P.tag g).map f) = (P.tag g).map (T ⊴ₗ f) := rfl

theorem translateRight_tag {g : G} {x y : (P.piece g).carrier} (f : x ⟶ y) :
    (P.translateRight T).map ((P.tag g).map f) = (P.tag g).map (f ⊵ᵣ T) := rfl

/-- The map `L_T(X ⋆ Y) ⟶ L_T(X) ⋆ Y`. -/
def leftMove (X Y : P.Homogeneous) :
    (P.translateLeft T).obj (P.products.obj X Y) ⟶ P.products.obj ((P.translateLeft T).obj X) Y :=
  (P.tag _).map ((P.product X.degree Y.degree).outer.leftIso T X.obj Y.obj).hom

/-- The map `X ⋆ R_T(Y) ⟶ R_T(X ⋆ Y)`. -/
def rightMove (X Y : P.Homogeneous) :
    P.products.obj X ((P.translateRight T).obj Y) ⟶ (P.translateRight T).obj (P.products.obj X Y) :=
  (P.tag _).map ((P.product X.degree Y.degree).outer.rightIso X.obj Y.obj T).inv

/-- The middle balancing `R_T(X) ⋆ Y ⟶ X ⋆ L_T(Y)`. -/
def balanceMove (X Y : P.Homogeneous) :
    P.products.obj ((P.translateRight T).obj X) Y ⟶ P.products.obj X ((P.translateLeft T).obj Y) :=
  (P.tag _).map ((P.product X.degree Y.degree).tensor.obj.balance X.obj T Y.obj).hom

variable (a : P.Reassociation)
local notation "tensorA" => OrthogonalSum.Products.Comparisons.reassociation (P.comparisons a)

theorem tag_right {g h : G} {x y : (P.piece g).carrier} (f : x ⟶ y) (z : (P.piece h).carrier) :
    (tensorA).right ((P.tag g).map f) ((P.tag h).obj z) =
      (P.tag (g*h)).map (((P.product g h).tensor.obj.first z).map f) :=
  P.presentation_map a f (𝟙 z)

theorem tag_left {g h : G} (x : (P.piece g).carrier) {y z : (P.piece h).carrier} (f : y ⟶ z) :
    (tensorA).left ((P.tag g).obj x) ((P.tag h).map f) =
      (P.tag (g*h)).map (((P.product g h).tensor.obj.second x).map f) :=
  P.presentation_map a (𝟙 x) f

end CatLib.PicardMultiplication
