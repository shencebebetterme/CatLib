/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-14 23:25:11 +08:00
-/
module

public import CatLib.TwoCategory.Monoidal.Pentagon
public import CatLib.TwoCategory.Monoidal.Naturality

/-! # Monoidal bicategories

We follow the diagrams in Schommer-Pries, *The Classification of
Two-Dimensional Extended Topological Field Theories*, Appendix C.1.
The tensor is a pseudofunctor. The associator and unitors are
pseudonatural equivalences. There are four invertible modifications,
the five-object equation SM1 and the two mixed unit equations SM2.
-/

@[expose] public section
noncomputable section
namespace CatLib.TwoCategory
open CategoryTheory Bicategory
set_option backward.isDefEq.respectTransparency false

namespace MonoidalCells
variable {B : Type*} [Bicategory B] (S : MonoidalCells B)
local infixl:71 " ⊠ " => S.obj
local infixl:85 " ⊡ " => S.map
local notation "α" => S.assoc
local notation "ℓ" => S.leftUnit
local notation "r" => S.rightUnit
local notation "I" => S.unit

/-- Paste the two triangles sharing the middle edge of a pentagon.
The last step shortens the path by applying the inverse pentagonator. -/
def trianglePentagon {M N P Q V : B}
    {f : M ⊠ N ⊠ P ⟶ M ⊠ V} {g : N ⊠ P ⟶ V} {h : N ⊠ (P ⊠ Q) ⟶ V ⊠ Q}
    (a : f ≅ α M N P ≫ 𝟙 M ⊡ g) (b : g ⊡ 𝟙 Q ≅ α N P Q ≫ h) :
    f ⊡ 𝟙 Q ≫ α M V Q ≅ α (M ⊠ N) P Q ≫ α M N (P ⊠ Q) ≫ 𝟙 M ⊡ h := by
  let x := α M N P ⊡ 𝟙 Q
  let y := α M (N ⊠ P) Q
  let u := (whiskerRightIso
    ((S.mapIso a (Iso.refl (𝟙 Q))).trans (S.compRight _ _ Q)) (α M V Q)).trans
      (α_ x (𝟙 M ⊡ g ⊡ 𝟙 Q) (α M V Q))
  let v := whiskerLeftIso x (S.assocNatural (𝟙 M) g (𝟙 Q))
  let w := whiskerLeftIso x (whiskerLeftIso y
    ((S.mapIso (Iso.refl (𝟙 M)) b).trans (S.compLeft M (α N P Q) h)))
  let t := (tailPentagon (S.pentagonFace M N P Q) (𝟙 M ⊡ h)).symm
  exact ((u.trans v).trans w).trans t

variable (M N P : B)

/-- Delete the second factor using the middle triangle. -/
def secondDirect :
    r M ⊡ 𝟙 N ⊡ 𝟙 P ≫ α M N P ≅
      α (M ⊠ I) N P ≫ α M I (N ⊠ P) ≫ 𝟙 M ⊡ ℓ (N ⊠ P) :=
  (S.assocFirst (r M) N P).trans
    (whiskerLeftIso (α (M ⊠ I) N P) (S.triangle M (N ⊠ P)))

/-- Delete the second factor using the middle and left triangles. -/
def secondViaPentagon :=
  S.trianglePentagon (S.triangle M N) (S.leftTriangle N P).symm

/-- Delete the third factor using the middle triangle. -/
def thirdDirect :
    r (M ⊠ N) ⊡ 𝟙 P ≫ α M N P ≅
      α (M ⊠ N) I P ≫ α M N (I ⊠ P) ≫ 𝟙 M ⊡ (𝟙 N ⊡ ℓ P) :=
  (whiskerRightIso (S.triangle (M ⊠ N) P) (α M N P)).trans
    ((α_ _ _ _).trans (whiskerLeftIso (α (M ⊠ N) I P) (S.assocLast M N (ℓ P))))

/-- Delete the third factor using the right and middle triangles. -/
def thirdViaPentagon :=
  S.trianglePentagon (S.rightTriangle M N) (S.triangle N P)

end MonoidalCells

/-- A weak monoidal structure on a bicategory, with the higher laws
expressed as equalities of pastings of invertible 2-cells. -/
structure MonoidalBicategory (B : Type*) [Bicategory B] extends cells : MonoidalCells B where
  naturality : cells.Naturality
  pentagonCoherence (M N P Q R : B) : cells.pasteFirst M N P Q R = cells.pasteLast M N P Q R
  secondUnit (M N P : B) : cells.secondDirect M N P = cells.secondViaPentagon M N P
  thirdUnit (M N P : B) : cells.thirdDirect M N P = cells.thirdViaPentagon M N P

end CatLib.TwoCategory
