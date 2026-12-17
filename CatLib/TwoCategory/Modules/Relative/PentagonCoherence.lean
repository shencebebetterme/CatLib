/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-14 23:03:12 +08:00
-/
module

public import CatLib.TwoCategory.Modules.Relative.MarkedPasting
public import CatLib.TwoCategory.Modules.Relative.MarkedNaturality

/-! # The five-object coherence equation for relative products

The three-dimensional associahedron has six pentagon faces and three
naturality squares. Paste them along the two routes from the shortest to
the longest reassociation path. Every face respects the specified maps
to the right-associated pure tensor. Consequently the two pastings agree
by density of the left-associated pure quintuples.
-/

@[expose] public section
noncomputable section
namespace CatLib.FiniteSemisimpleBimoduleCategory
open CategoryTheory
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000
universe u

variable {k : Type u} [Field k] [IsAlgClosed k] [CharZero k] {I : Type*}
    {A B C D E H : Type (u+1)} [Category.{u} A] [Category.{u} B] [Category.{u} C]
    [Category.{u} D] [Category.{u} E] [Category.{u} H]
    [FusionCategory k A] [FusionCategory k B] [FusionCategory k C]
    [FusionCategory k D] [FusionCategory k E] [FusionCategory k H]

namespace MarkedFamily
local infixl:71 " ⊠ " => tensor
local infixr:65 " ⋆ " => Arrow.comp
local infixl:71 " ⊡ " => Arrow.tensor
local notation "ι" => Arrow.id
local notation "α" => Arrow.assoc

/-- The first naturality square, with the two unchanged inputs grouped on the right. -/
def Cell.assocFirst {M M' : MarkedFamily k I A B} (F : Arrow M M')
    (N : MarkedFamily k I B C) (P : MarkedFamily k I C D) :
    Cell (F ⊡ ι N ⊡ ι P ⋆ α M' N P) (α M N P ⋆ F ⊡ ι (N ⊠ P)) :=
  (assocNatural F (ι N) (ι P)).trans (((refl F).tensor (tensorId N P)).pre (α M N P))

/-- The last naturality square, with the two unchanged inputs grouped on the left. -/
def Cell.assocLast (M : MarkedFamily k I A B) (N : MarkedFamily k I B C)
    {P P' : MarkedFamily k I C D} (F : Arrow P P') :
    Cell (ι (M ⊠ N) ⊡ F ⋆ α M N P') (α M N P ⋆ ι M ⊡ (ι N ⊡ F)) :=
  (((tensorId M N).symm.tensor (refl F)).post (α M N P')).trans (assocNatural (ι M) (ι N) F)

variable (M : MarkedFamily k I A B) (N : MarkedFamily k I B C) (P : MarkedFamily k I C D)
    (Q : MarkedFamily k I D E) (R : MarkedFamily k I E H)

/-- Three associators from the left to the right comb. -/
def shortest : Arrow (M ⊠ N ⊠ P ⊠ Q ⊠ R) (M ⊠ (N ⊠ (P ⊠ (Q ⊠ R)))) :=
  α (M ⊠ N ⊠ P) Q R ⋆ α (M ⊠ N) P (Q ⊠ R) ⋆ α M N (P ⊠ (Q ⊠ R))

/-- Six associators from the left to the right comb. -/
def longest : Arrow (M ⊠ N ⊠ P ⊠ Q ⊠ R) (M ⊠ (N ⊠ (P ⊠ (Q ⊠ R)))) :=
  α M N P ⊡ ι Q ⊡ ι R ⋆ α M (N ⊠ P) Q ⊡ ι R ⋆ ι M ⊡ α N P Q ⊡ ι R ⋆
    α M (N ⊠ (P ⊠ Q)) R ⋆ ι M ⊡ α N (P ⊠ Q) R ⋆ ι M ⊡ (ι N ⊡ α P Q R)

/-- First paste the pentagon for the last two inputs treated as one.
This route uses three pentagons and the first and middle naturality squares. -/
def pasteFirst : Cell (shortest M N P Q R) (longest M N P Q R) := by
  let x := α M N P ⊡ ι Q ⊡ ι R
  let y := α M (N ⊠ P) Q ⊡ ι R
  let z := ι M ⊡ α N (P ⊠ Q) R ⋆ ι M ⊡ (ι N ⊡ α P Q R)
  let a := (Cell.pentagonFace M N P (Q ⊠ R)).pre (α (M ⊠ N ⊠ P) Q R)
  let b := (Cell.assocFirst (α M N P) Q R).symm.tailSquare
    (α M (N ⊠ P) (Q ⊠ R) ⋆ ι M ⊡ α N P (Q ⊠ R))
  let c := ((Cell.pentagonFace M (N ⊠ P) Q R).tailPentagon (ι M ⊡ α N P (Q ⊠ R))).pre x
  let d := ((((Cell.pentagonFace N P Q R).pentagonOnLeft M).pre (α M (N ⊠ P ⊠ Q) R)).pre y).pre x
  let e := (((Cell.assocNatural (ι M) (α N P Q) (ι R)).symm.tailSquare z).pre y).pre x
  exact (((a.trans b).trans c).trans d).trans e

/-- First paste the pentagon for the first two inputs treated as one.
This route uses the other three pentagons and the last naturality square. -/
def pasteLast : Cell (shortest M N P Q R) (longest M N P Q R) := by
  let x := α (M ⊠ N) P Q ⊡ ι R
  let y := α (M ⊠ N) (P ⊠ Q) R
  let z := ι M ⊡ (ι N ⊡ α P Q R)
  let a := (Cell.pentagonFace (M ⊠ N) P Q R).tailPentagon (α M N (P ⊠ (Q ⊠ R)))
  let b := ((Cell.assocLast M N (α P Q R)).pre y).pre x
  let c := ((Cell.pentagonFace M N (P ⊠ Q) R).tailPentagon z).pre x
  let d := ((Cell.pentagonFace M N P Q).pentagonOnRight R).tailPentagon
    (α M (N ⊠ (P ⊠ Q)) R ⋆ ι M ⊡ α N (P ⊠ Q) R ⋆ z)
  exact ((a.trans b).trans c).trans d

end MarkedFamily

section
open MarkedFamily
variable (M : FiniteSemisimpleBimoduleCategory.{u+1,u} k A B)
    (N : FiniteSemisimpleBimoduleCategory.{u+1,u} k B C)
    (P : FiniteSemisimpleBimoduleCategory.{u+1,u} k C D)
    (Q : FiniteSemisimpleBimoduleCategory.{u+1,u} k D E)
    (R : FiniteSemisimpleBimoduleCategory.{u+1,u} k E H)

/-- The two pastings of pentagonators and naturality squares agree on every
fivefold relative product. This is an equality of bimodule 2-isomorphisms. -/
theorem relativePentagonCoherence :
    let W := (((M.carrier × N.carrier) × P.carrier) × Q.carrier) × R.carrier
    let a : MarkedFamily k W A B := ⟨M, fun i => i.1.1.1.1⟩
    let b : MarkedFamily k W B C := ⟨N, fun i => i.1.1.1.2⟩
    let c : MarkedFamily k W C D := ⟨P, fun i => i.1.1.2⟩
    let d : MarkedFamily k W D E := ⟨Q, fun i => i.1.2⟩
    let e : MarkedFamily k W E H := ⟨R, fun i => i.2⟩
    (a.pasteFirst b c d e).iso = (a.pasteLast b c d e).iso := by
  intro W a b c d e
  exact (a.pasteFirst b c d e).eq_of_dense (a.pasteLast b c d e)
    (M.five_dense N P Q R) (fun _ => rfl)

end
end CatLib.FiniteSemisimpleBimoduleCategory
