/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-14 23:23:24 +08:00
-/
module

public import CatLib.TwoCategory.Gray.Monoid
public import Mathlib.CategoryTheory.Bicategory.NaturalTransformation.Pseudo
public import Mathlib.CategoryTheory.Bicategory.Adjunction.Basic

/-! # Constraints and invertible cells of a monoidal bicategory

We use the pointwise formulation of pseudonatural equivalences. Each
component is the forward map of a chosen bicategorical equivalence.
The associator goes from left to right and both unitors delete a unit.
-/

@[expose] public section
noncomputable section
namespace CatLib.TwoCategory
open CategoryTheory Bicategory
set_option backward.isDefEq.respectTransparency false

/-- The tensor, the unit and the three pseudonatural equivalences. -/
structure MonoidalConstraints (B : Type*) [Bicategory B] where
  tensor : B × B ⥤ᵖ B
  unit : B
  associator : Pseudofunctor.StrongTrans (Gray.tensorLeft tensor) (Gray.tensorRight tensor)
  leftUnitor : Pseudofunctor.StrongTrans
    ((Bicategory.Prod.sectR unit B).toPseudofunctor.comp tensor) (Pseudofunctor.id _)
  rightUnitor : Pseudofunctor.StrongTrans
    ((Bicategory.Prod.sectL B unit).toPseudofunctor.comp tensor) (Pseudofunctor.id _)
  assocEquiv (X Y Z : B) : Bicategory.Equivalence (tensor.obj (tensor.obj (X,Y),Z))
    (tensor.obj (X,tensor.obj (Y,Z)))
  leftEquiv (X : B) : Bicategory.Equivalence (tensor.obj (unit,X)) X
  rightEquiv (X : B) : Bicategory.Equivalence (tensor.obj (X,unit)) X
  assoc_hom (X Y Z : B) : (assocEquiv X Y Z).hom = associator.app ((X,Y),Z)
  left_hom (X : B) : (leftEquiv X).hom = leftUnitor.app X
  right_hom (X : B) : (rightEquiv X).hom = rightUnitor.app X

namespace MonoidalConstraints
variable {B : Type*} [Bicategory B] (S : MonoidalConstraints B)
    {M M' M'' N N' N'' P P' : B}

abbrev obj (X Y : B) := S.tensor.obj (X,Y)

abbrev map (f : M ⟶ M') (g : N ⟶ N') : S.obj M N ⟶ S.obj M' N' :=
  S.tensor.map (X := (M,N)) (Y := (M',N')) (f,g)

abbrev mapIso {f f' : M ⟶ M'} {g g' : N ⟶ N'} (i : f ≅ f') (j : g ≅ g') :
    S.map f g ≅ S.map f' g' :=
  (S.tensor.mapFunctor (M,N) (M',N')).mapIso (i.prod j)

abbrev tensorId (X Y : B) : S.map (𝟙 X) (𝟙 Y) ≅ 𝟙 (S.obj X Y) :=
  S.tensor.mapId (X,Y)

abbrev tensorComp (f : M ⟶ M') (g : N ⟶ N') (h : M' ⟶ M'') (k : N' ⟶ N'') :
    S.map f g ≫ S.map h k ≅ S.map (f ≫ h) (g ≫ k) :=
  (S.tensor.mapComp (a := (M,N)) (b := (M',N')) (c := (M'',N'')) (f,g) (h,k)).symm

abbrev assoc (X Y Z : B) : S.obj (S.obj X Y) Z ⟶ S.obj X (S.obj Y Z) :=
  S.associator.app ((X,Y),Z)

abbrev leftUnit (X : B) : S.obj S.unit X ⟶ X := S.leftUnitor.app X
abbrev rightUnit (X : B) : S.obj X S.unit ⟶ X := S.rightUnitor.app X

abbrev assocNatural (f : M ⟶ M') (g : N ⟶ N') (h : P ⟶ P') :
    S.map (S.map f g) h ≫ S.assoc M' N' P' ≅ S.assoc M N P ≫ S.map f (S.map g h) :=
  S.associator.naturality (a := ((M,N),P)) (b := ((M',N'),P')) ((f,g),h)

abbrev leftUnitNatural (f : M ⟶ M') :
    S.map (𝟙 S.unit) f ≫ S.leftUnit M' ≅ S.leftUnit M ≫ f :=
  S.leftUnitor.naturality f

abbrev rightUnitNatural (f : M ⟶ M') :
    S.map f (𝟙 S.unit) ≫ S.rightUnit M' ≅ S.rightUnit M ≫ f :=
  S.rightUnitor.naturality f

end MonoidalConstraints

/-- The four invertible modifications before imposing their naturality
and the higher coherence laws. -/
structure MonoidalCells (B : Type*) [Bicategory B] extends ops : MonoidalConstraints B where
  pentagon (M N P Q : B) :
    ops.assoc (ops.obj M N) P Q ≫ ops.assoc M N (ops.obj P Q) ≅
      (ops.map (ops.assoc M N P) (𝟙 Q) ≫ ops.assoc M (ops.obj N P) Q) ≫
        ops.map (𝟙 M) (ops.assoc N P Q)
  leftTriangle (M N : B) :
    ops.assoc unit M N ≫ ops.leftUnit (ops.obj M N) ≅ ops.map (ops.leftUnit M) (𝟙 N)
  triangle (M N : B) :
    ops.map (ops.rightUnit M) (𝟙 N) ≅ ops.assoc M unit N ≫ ops.map (𝟙 M) (ops.leftUnit N)
  rightTriangle (M N : B) :
    ops.rightUnit (ops.obj M N) ≅ ops.assoc M N unit ≫ ops.map (𝟙 M) (ops.rightUnit N)

end CatLib.TwoCategory
