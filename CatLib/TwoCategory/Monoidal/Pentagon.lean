/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-14 23:23:26 +08:00
-/
module

public import CatLib.TwoCategory.Monoidal.Cells

/-! # The two pastings for the five-object monoidal bicategory law

The three-dimensional associahedron has six pentagon faces and three
naturality squares. Both pastings compare the same three-step and six-step
reassociations. All composites of 1-cells are associated to the right.
-/

@[expose] public section
noncomputable section
namespace CatLib.TwoCategory.MonoidalCells
open CategoryTheory Bicategory
set_option backward.isDefEq.respectTransparency false

variable {B : Type*} [Bicategory B] (S : MonoidalCells B)

local infixl:71 " ⊠ " => S.obj
local infixl:85 " ⊡ " => S.map
local notation "α" => S.assoc

section
variable {L M N P Q R : B} {f : L ⟶ M} {g : M ⟶ P} {x : L ⟶ N} {y : N ⟶ P}
    {a : L ⟶ N} {b : N ⟶ Q} {c : Q ⟶ P}

/-- Append a common path to both sides of a square. -/
def tailSquare (s : f ≫ g ≅ x ≫ y) (h : P ⟶ R) :
    f ≫ g ≫ h ≅ x ≫ y ≫ h :=
  (α_ f g h).symm.trans ((whiskerRightIso s h).trans (α_ x y h))

/-- Append a common path to both sides of a pentagon. -/
def tailPentagon (s : f ≫ g ≅ a ≫ b ≫ c) (h : P ⟶ R) :
    f ≫ g ≫ h ≅ a ≫ b ≫ c ≫ h :=
  (α_ f g h).symm.trans ((whiskerRightIso s h).trans
    ((α_ a (b ≫ c) h).trans (whiskerLeftIso a (α_ b c h))))

/-- Distribute a composite over a fixed right tensor factor. -/
def compRight (f : L ⟶ M) (g : M ⟶ P) (V : B) :
    (f ≫ g) ⊡ 𝟙 V ≅ f ⊡ 𝟙 V ≫ g ⊡ 𝟙 V :=
  ((S.tensorComp f (𝟙 V) g (𝟙 V)).trans
    (S.mapIso (Iso.refl (f ≫ g)) (λ_ (𝟙 V)))).symm

/-- Distribute a composite over a fixed left tensor factor. -/
def compLeft (V : B) (f : L ⟶ M) (g : M ⟶ P) :
    𝟙 V ⊡ (f ≫ g) ≅ 𝟙 V ⊡ f ≫ 𝟙 V ⊡ g :=
  ((S.tensorComp (𝟙 V) f (𝟙 V) g).trans
    (S.mapIso (λ_ (𝟙 V)) (Iso.refl (f ≫ g)))).symm

/-- Tensor a pentagon on the right and expand its edges by the compositor. -/
def pentagonOnRight (s : f ≫ g ≅ a ≫ b ≫ c) (V : B) :
    f ⊡ 𝟙 V ≫ g ⊡ 𝟙 V ≅ a ⊡ 𝟙 V ≫ b ⊡ 𝟙 V ≫ c ⊡ 𝟙 V :=
  (S.compRight f g V).symm.trans ((S.mapIso s (Iso.refl (𝟙 V))).trans
    ((S.compRight a (b ≫ c) V).trans (whiskerLeftIso (a ⊡ 𝟙 V) (S.compRight b c V))))

/-- Tensor a pentagon on the left and expand its edges by the compositor. -/
def pentagonOnLeft (s : f ≫ g ≅ a ≫ b ≫ c) (V : B) :
    𝟙 V ⊡ f ≫ 𝟙 V ⊡ g ≅ 𝟙 V ⊡ a ≫ 𝟙 V ⊡ b ≫ 𝟙 V ⊡ c :=
  (S.compLeft V f g).symm.trans ((S.mapIso (Iso.refl (𝟙 V)) s).trans
    ((S.compLeft V a (b ≫ c)).trans (whiskerLeftIso (𝟙 V ⊡ a) (S.compLeft V b c))))

end

/-- Express both paths in a pentagon with right-associated composition. -/
def pentagonFace (M N P Q : B) :
    α (M ⊠ N) P Q ≫ α M N (P ⊠ Q) ≅
      α M N P ⊡ 𝟙 Q ≫ α M (N ⊠ P) Q ≫ 𝟙 M ⊡ α N P Q :=
  (S.pentagon M N P Q).trans (α_ _ _ _)

/-- Naturality in the first variable after contracting the last two identities. -/
def assocFirst {M M' : B} (F : M ⟶ M') (N P : B) :
    F ⊡ 𝟙 N ⊡ 𝟙 P ≫ α M' N P ≅ α M N P ≫ F ⊡ 𝟙 (N ⊠ P) :=
  (S.assocNatural F (𝟙 N) (𝟙 P)).trans
    (whiskerLeftIso (α M N P) (S.mapIso (Iso.refl F) (S.tensorId N P)))

/-- Naturality in the last variable after expanding the first identity. -/
def assocLast (M N : B) {P P' : B} (F : P ⟶ P') :
    𝟙 (M ⊠ N) ⊡ F ≫ α M N P' ≅ α M N P ≫ 𝟙 M ⊡ (𝟙 N ⊡ F) :=
  (whiskerRightIso (S.mapIso (S.tensorId M N).symm (Iso.refl F)) (α M N P')).trans
    (S.assocNatural (𝟙 M) (𝟙 N) F)

variable (M N P Q R : B)

/-- Three associators from the fully left-associated product to the right-associated one. -/
def shortest : (M ⊠ N ⊠ P ⊠ Q ⊠ R) ⟶ (M ⊠ (N ⊠ (P ⊠ (Q ⊠ R)))) :=
  α (M ⊠ N ⊠ P) Q R ≫ α (M ⊠ N) P (Q ⊠ R) ≫ α M N (P ⊠ (Q ⊠ R))

/-- Six associators between the same objects. -/
def longest : (M ⊠ N ⊠ P ⊠ Q ⊠ R) ⟶ (M ⊠ (N ⊠ (P ⊠ (Q ⊠ R)))) :=
  α M N P ⊡ 𝟙 Q ⊡ 𝟙 R ≫ α M (N ⊠ P) Q ⊡ 𝟙 R ≫ 𝟙 M ⊡ α N P Q ⊡ 𝟙 R ≫
    α M (N ⊠ (P ⊠ Q)) R ≫ 𝟙 M ⊡ α N (P ⊠ Q) R ≫ 𝟙 M ⊡ (𝟙 N ⊡ α P Q R)

/-- Start with the pentagon grouping the last two inputs. This pasting uses
three pentagons and the first and middle naturality squares. -/
def pasteFirst : S.shortest M N P Q R ≅ S.longest M N P Q R := by
  let x := α M N P ⊡ 𝟙 Q ⊡ 𝟙 R
  let y := α M (N ⊠ P) Q ⊡ 𝟙 R
  let z := 𝟙 M ⊡ α N (P ⊠ Q) R ≫ 𝟙 M ⊡ (𝟙 N ⊡ α P Q R)
  let a := whiskerLeftIso (α (M ⊠ N ⊠ P) Q R) (S.pentagonFace M N P (Q ⊠ R))
  let b := tailSquare (S.assocFirst (α M N P) Q R).symm
    (α M (N ⊠ P) (Q ⊠ R) ≫ 𝟙 M ⊡ α N P (Q ⊠ R))
  let c := whiskerLeftIso x (tailPentagon (S.pentagonFace M (N ⊠ P) Q R) (𝟙 M ⊡ α N P (Q ⊠ R)))
  let d := whiskerLeftIso x (whiskerLeftIso y (whiskerLeftIso (α M (N ⊠ P ⊠ Q) R)
    (S.pentagonOnLeft (S.pentagonFace N P Q R) M)))
  let e := whiskerLeftIso x (whiskerLeftIso y
    (tailSquare (S.assocNatural (𝟙 M) (α N P Q) (𝟙 R)).symm z))
  exact (((a.trans b).trans c).trans d).trans e

/-- Start with the pentagon grouping the first two inputs. This pasting uses
the remaining three pentagons and the last naturality square. -/
def pasteLast : S.shortest M N P Q R ≅ S.longest M N P Q R := by
  let x := α (M ⊠ N) P Q ⊡ 𝟙 R
  let y := α (M ⊠ N) (P ⊠ Q) R
  let z := 𝟙 M ⊡ (𝟙 N ⊡ α P Q R)
  let a := tailPentagon (S.pentagonFace (M ⊠ N) P Q R) (α M N (P ⊠ (Q ⊠ R)))
  let b := whiskerLeftIso x (whiskerLeftIso y (S.assocLast M N (α P Q R)))
  let c := whiskerLeftIso x (tailPentagon (S.pentagonFace M N (P ⊠ Q) R) z)
  let d := tailPentagon (S.pentagonOnRight (S.pentagonFace M N P Q) R)
    (α M (N ⊠ (P ⊠ Q)) R ≫ 𝟙 M ⊡ α N (P ⊠ Q) R ≫ z)
  exact ((a.trans b).trans c).trans d

end CatLib.TwoCategory.MonoidalCells
