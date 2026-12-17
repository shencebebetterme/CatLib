/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-14 23:06:59 +08:00
-/
module

public import CatLib.TwoCategory.Modules.Relative.PentagonCoherence
public import CatLib.TwoCategory.Modules.Relative.UnitDensity
public import CatLib.TwoCategory.Modules.Relative.MarkedUnits

/-! # The two unit coherence laws for the pentagonator

Insert a regular bimodule in either interior position of a fourfold
product. The direct path removes it with one triangle and uses
associator naturality. The other path uses two triangles, a naturality
square, and the inverse pentagonator. Each pasting respects the point
comparisons, and the pure tensors with the regular input fixed at the
tensor unit detect equality.
-/

@[expose] public section
noncomputable section
namespace CatLib.FiniteSemisimpleBimoduleCategory
open CategoryTheory
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1400000
universe u

variable {k : Type u} [Field k] [IsAlgClosed k] [CharZero k] {I : Type*}
    {A B C D E : Type (u+1)} [Category.{u} A] [Category.{u} B] [Category.{u} C]
    [Category.{u} D] [Category.{u} E]
    [FusionCategory k A] [FusionCategory k B] [FusionCategory k C]
    [FusionCategory k D] [FusionCategory k E]

namespace MarkedFamily
local infixl:71 " ⊠ " => tensor
local infixr:65 " ⋆ " => Arrow.comp
local infixl:71 " ⊡ " => Arrow.tensor
local notation "ι" => Arrow.id
local notation "α" => Arrow.assoc
local notation "ℓ" => Arrow.leftUnit
local notation "r" => Arrow.rightUnit
local notation "U" => unit k I

namespace Cell
section
variable {M : MarkedFamily k I A B} {N : MarkedFamily k I B C} {P : MarkedFamily k I C D}
    {Q : MarkedFamily k I D E} {V : MarkedFamily k I B D}
    {f : Arrow (M ⊠ N ⊠ P) (M ⊠ V)} {g : Arrow (N ⊠ P) V}
    {h : Arrow (N ⊠ (P ⊠ Q)) (V ⊠ Q)}

/-- Paste two triangle cells across the naturality of the middle input
and use the inverse pentagonator to shorten the reassociation path. -/
def trianglePentagon (a : Cell f (α M N P ⋆ ι M ⊡ g)) (b : Cell (g ⊡ ι Q) (α N P Q ⋆ h)) :
    Cell (f ⊡ ι Q ⋆ α M V Q)
      (α (M ⊠ N) P Q ⋆ α M N (P ⊠ Q) ⋆ ι M ⊡ h) := by
  let x := α M N P ⊡ ι Q
  let y := α M (N ⊠ P) Q
  let u := (((a.tensor (refl (ι Q))).trans (compRight _ _ Q)).post (α M V Q)).trans
    (assoc x (ι M ⊡ g ⊡ ι Q) (α M V Q))
  let v := (assocNatural (ι M) g (ι Q)).pre x
  let w := ((((refl (ι M)).tensor b).trans (compLeft M (α N P Q) h)).pre y).pre x
  let t := ((pentagonFace M N P Q).tailPentagon (ι M ⊡ h)).symm
  exact ((u.trans v).trans w).trans t

end

variable (M : MarkedFamily k I A B) (N : MarkedFamily k I B C) (P : MarkedFamily k I C D)

/-- Direct pasting for a regular bimodule in the second position. -/
def secondDirect :
    Cell (r M ⊡ ι N ⊡ ι P ⋆ α M N P)
      (α (M ⊠ (U) B) N P ⋆ α M ((U) B) (N ⊠ P) ⋆ ι M ⊡ ℓ (N ⊠ P)) :=
  (assocFirst (r M) N P).trans ((triangle M (N ⊠ P)).pre (α (M ⊠ (U) B) N P))

/-- Pasting with the pentagonator for a regular second factor. -/
def secondViaPentagon :
    Cell (r M ⊡ ι N ⊡ ι P ⋆ α M N P)
      (α (M ⊠ (U) B) N P ⋆ α M ((U) B) (N ⊠ P) ⋆ ι M ⊡ ℓ (N ⊠ P)) :=
  trianglePentagon (triangle M N) (leftTriangle N P).symm

/-- Direct pasting for a regular bimodule in the third position. -/
def thirdDirect :
    Cell (r (M ⊠ N) ⊡ ι P ⋆ α M N P)
      (α (M ⊠ N) ((U) C) P ⋆ α M N ((U) C ⊠ P) ⋆ ι M ⊡ (ι N ⊡ ℓ P)) :=
  ((triangle (M ⊠ N) P).post (α M N P)).trans
    ((assoc _ _ _).trans ((assocLast M N (ℓ P)).pre (α (M ⊠ N) ((U) C) P)))

/-- Pasting with the pentagonator for a regular third factor. -/
def thirdViaPentagon :
    Cell (r (M ⊠ N) ⊡ ι P ⋆ α M N P)
      (α (M ⊠ N) ((U) C) P ⋆ α M N ((U) C ⊠ P) ⋆ ι M ⊡ (ι N ⊡ ℓ P)) :=
  trianglePentagon (rightTriangle M N) (triangle N P)

end Cell
end MarkedFamily

open MarkedFamily
variable (M : FiniteSemisimpleBimoduleCategory.{u+1,u} k A B)
    (N : FiniteSemisimpleBimoduleCategory.{u+1,u} k B C)
    (P : FiniteSemisimpleBimoduleCategory.{u+1,u} k C D)

/-- The pentagonator and the middle and left triangles satisfy the
unit coherence equation at the four objects `M, 𝟙, N, P`. -/
theorem relativeSecondUnitCoherence :
    let W := (M.carrier × N.carrier) × P.carrier
    let a : MarkedFamily k W A B := ⟨M, fun i => i.1.1⟩
    let b : MarkedFamily k W B C := ⟨N, fun i => i.1.2⟩
    let c : MarkedFamily k W C D := ⟨P, fun i => i.2⟩
    (Cell.secondDirect a b c).iso = (Cell.secondViaPentagon a b c).iso := by
  intro W a b c
  apply Iso.ext
  apply M.fourUnitSecond_ext N P
  intro m n p
  exact (Cell.secondDirect a b c).app_eq (Cell.secondViaPentagon a b c) ((m,n),p)

/-- The pentagonator and the right and middle triangles satisfy the
unit coherence equation at the four objects `M, N, 𝟙, P`. -/
theorem relativeThirdUnitCoherence :
    let W := (M.carrier × N.carrier) × P.carrier
    let a : MarkedFamily k W A B := ⟨M, fun i => i.1.1⟩
    let b : MarkedFamily k W B C := ⟨N, fun i => i.1.2⟩
    let c : MarkedFamily k W C D := ⟨P, fun i => i.2⟩
    (Cell.thirdDirect a b c).iso = (Cell.thirdViaPentagon a b c).iso := by
  intro W a b c
  apply Iso.ext
  apply M.fourUnitThird_ext N P
  intro m n p
  exact (Cell.thirdDirect a b c).app_eq (Cell.thirdViaPentagon a b c) ((m,n),p)

end CatLib.FiniteSemisimpleBimoduleCategory
