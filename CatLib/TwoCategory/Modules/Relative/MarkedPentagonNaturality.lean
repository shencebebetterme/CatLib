/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-14 23:02:46 +08:00
-/
module

public import CatLib.TwoCategory.Modules.Relative.MarkedCompositor
public import CatLib.TwoCategory.Modules.Relative.MarkedPentagon
public import CatLib.TwoCategory.Modules.Relative.MarkedNaturality

/-! # Naturality pastings for the marked pentagon

A naturality square can be pasted along a composite, or tensored with a
functor on either side. These operations give the two naturality squares
of the short and long paths around the pentagon.
-/

@[expose] public section
noncomputable section
namespace CatLib.FiniteSemisimpleBimoduleCategory.MarkedFamily.Cell
open CategoryTheory
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1400000
universe u

variable {k : Type u} [Field k] [IsAlgClosed k] [CharZero k] {I : Type*}
    {A B C D E : Type (u+1)}
    [Category.{u} A] [Category.{u} B] [Category.{u} C] [Category.{u} D] [Category.{u} E]
    [FusionCategory k A] [FusionCategory k B] [FusionCategory k C] [FusionCategory k D] [FusionCategory k E]

local infixl:71 " ⊠ " => MarkedFamily.tensor
local infixr:65 " ⋆ " => Arrow.comp
local infixl:71 " ⊡ " => Arrow.tensor
local notation "ι" => Arrow.id
local notation "α" => Arrow.assoc

section
variable {L M N L' M' N' : MarkedFamily k I B C}
    {f : Arrow L L'} {g : Arrow M M'} {h : Arrow N N'}
    {a : Arrow L M} {b : Arrow M N} {a' : Arrow L' M'} {b' : Arrow M' N'}

/-- Compose two naturality squares along their shared edge. -/
def pasteNatural (p : Cell (f ⋆ a') (a ⋆ g)) (q : Cell (g ⋆ b') (b ⋆ h)) :
    Cell (f ⋆ (a' ⋆ b')) ((a ⋆ b) ⋆ h) :=
  (assoc f a' b').symm.trans ((p.post b').trans
    ((assoc a g b').trans ((q.pre a).trans (assoc a b h).symm)))

/-- Tensor a naturality square with the identity square on a functor to its right. -/
def naturalOnRight {X Y : MarkedFamily k I C D} (p : Cell (f ⋆ a') (a ⋆ g)) (v : Arrow X Y) :
    Cell (f ⊡ v ⋆ a' ⊡ ι Y) (a ⊡ ι X ⋆ g ⊡ v) :=
  (tensorComp f v a' (ι Y)).trans
    ((p.tensor ((rightUnitor v).trans (leftUnitor v).symm)).trans (tensorComp a (ι X) g v).symm)

/-- Tensor a naturality square with the identity square on a functor to its left. -/
def naturalOnLeft {X Y : MarkedFamily k I A B} (p : Cell (f ⋆ a') (a ⋆ g)) (v : Arrow X Y) :
    Cell (v ⊡ f ⋆ ι Y ⊡ a') (ι X ⊡ a ⋆ v ⊡ g) :=
  (tensorComp v f (ι Y) a').trans
    ((((rightUnitor v).trans (leftUnitor v).symm).tensor p).trans (tensorComp (ι X) a v g).symm)

end

variable {M M' : MarkedFamily k I A B} {N N' : MarkedFamily k I B C}
    {P P' : MarkedFamily k I C D} {Q Q' : MarkedFamily k I D E}
    (F : Arrow M M') (G : Arrow N N') (H : Arrow P P') (K : Arrow Q Q')

/-- Slide the four functors through the short path of the pentagon. -/
def pentagonShortNatural :
    Cell (F ⊡ G ⊡ H ⊡ K ⋆ (α (M' ⊠ N') P' Q' ⋆ α M' N' (P' ⊠ Q')))
      ((α (M ⊠ N) P Q ⋆ α M N (P ⊠ Q)) ⋆ F ⊡ (G ⊡ (H ⊡ K))) :=
  (assocNatural (F ⊡ G) H K).pasteNatural (assocNatural F G (H ⊡ K))

/-- Slide the four functors through the long path of the pentagon. -/
def pentagonLongNatural :
    Cell (F ⊡ G ⊡ H ⊡ K ⋆ ((α M' N' P' ⊡ ι Q' ⋆ α M' (N' ⊠ P') Q') ⋆ ι M' ⊡ α N' P' Q'))
      (((α M N P ⊡ ι Q ⋆ α M (N ⊠ P) Q) ⋆ ι M ⊡ α N P Q) ⋆ F ⊡ (G ⊡ (H ⊡ K))) :=
  (((assocNatural F G H).naturalOnRight K).pasteNatural (assocNatural F (G ⊡ H) K)).pasteNatural
    ((assocNatural G H K).naturalOnLeft F)

/-- First use naturality of the short path, then the pentagon at the source. -/
def pentagonAtSource :
    Cell (F ⊡ G ⊡ H ⊡ K ⋆ (α (M' ⊠ N') P' Q' ⋆ α M' N' (P' ⊠ Q')))
      (((α M N P ⊡ ι Q ⋆ α M (N ⊠ P) Q) ⋆ ι M ⊡ α N P Q) ⋆ F ⊡ (G ⊡ (H ⊡ K))) :=
  (pentagonShortNatural F G H K).trans ((pentagon M N P Q).post (F ⊡ (G ⊡ (H ⊡ K))))

/-- First use the pentagon at the target, then naturality of the long path. -/
def pentagonAtTarget :
    Cell (F ⊡ G ⊡ H ⊡ K ⋆ (α (M' ⊠ N') P' Q' ⋆ α M' N' (P' ⊠ Q')))
      (((α M N P ⊡ ι Q ⋆ α M (N ⊠ P) Q) ⋆ ι M ⊡ α N P Q) ⋆ F ⊡ (G ⊡ (H ⊡ K))) :=
  ((pentagon M' N' P' Q').pre (F ⊡ G ⊡ H ⊡ K)).trans (pentagonLongNatural F G H K)

end CatLib.FiniteSemisimpleBimoduleCategory.MarkedFamily.Cell
