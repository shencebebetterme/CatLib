/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-14 23:01:31 +08:00
-/
module

public import CatLib.TwoCategory.Modules.Relative.MarkedCompositor
public import CatLib.TwoCategory.Modules.Relative.MarkedPentagon

/-! # Pasting the pentagonator on subwords of a tensor product

Pasting at an initial segment uses ordinary functor associativity. Pasting
inside either argument of a product uses the tensor compositor.
-/

@[expose] public section
noncomputable section
namespace CatLib.FiniteSemisimpleBimoduleCategory.MarkedFamily
open CategoryTheory
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 850000
universe u

variable {k : Type u} [Field k] [IsAlgClosed k] [CharZero k] {I : Type*}
    {A B C D E : Type (u+1)}
    [Category.{u} A] [Category.{u} B] [Category.{u} C] [Category.{u} D] [Category.{u} E]
    [FusionCategory k A] [FusionCategory k B] [FusionCategory k C] [FusionCategory k D] [FusionCategory k E]

local infixl:71 " ⊠ " => tensor
local infixr:65 " ⋆ " => Arrow.comp
local infixl:71 " ⊡ " => Arrow.tensor
local notation "ι" => Arrow.id
local notation "α" => Arrow.assoc

namespace Cell

section
variable {L M N P Q R : MarkedFamily k I B C}
   {f : Arrow L M} {g : Arrow M P} {x : Arrow L N} {y : Arrow N P}
   {a : Arrow L N} {b : Arrow N Q} {c : Arrow Q P}

/-- Follow both sides of a square by the same path, preserving right association. -/
def tailSquare (s : Cell (f ⋆ g) (x ⋆ y)) (h : Arrow P R) :
    Cell (f ⋆ g ⋆ h) (x ⋆ y ⋆ h) :=
  (assoc f g h).symm.trans ((s.post h).trans (assoc x y h))

/-- Follow both sides of a pentagon by the same path. -/
def tailPentagon (s : Cell (f ⋆ g) (a ⋆ b ⋆ c)) (h : Arrow P R) :
    Cell (f ⋆ g ⋆ h) (a ⋆ b ⋆ c ⋆ h) :=
  (assoc f g h).symm.trans ((s.post h).trans
    ((assoc a (b ⋆ c) h).trans ((assoc b c h).pre a)))

/-- Distribute a composable pair over a fixed right tensor factor. -/
def compRight (f : Arrow L M) (g : Arrow M P) (V : MarkedFamily k I C D) :
    Cell ((f ⋆ g) ⊡ ι V) (f ⊡ ι V ⋆ g ⊡ ι V) :=
  ((tensorComp f (ι V) g (ι V)).trans ((refl (f ⋆ g)).tensor (leftUnitor (ι V)))).symm

/-- Distribute a composable pair over a fixed left tensor factor. -/
def compLeft (V : MarkedFamily k I A B) (f : Arrow L M) (g : Arrow M P) :
    Cell (ι V ⊡ (f ⋆ g)) (ι V ⊡ f ⋆ ι V ⊡ g) :=
  ((tensorComp (ι V) f (ι V) g).trans ((leftUnitor (ι V)).tensor (refl (f ⋆ g)))).symm

/-- Tensor a pentagon on the right and expand its edges by the compositor. -/
def pentagonOnRight (s : Cell (f ⋆ g) (a ⋆ b ⋆ c)) (V : MarkedFamily k I C D) :
    Cell (f ⊡ ι V ⋆ g ⊡ ι V) (a ⊡ ι V ⋆ b ⊡ ι V ⋆ c ⊡ ι V) :=
  (compRight f g V).symm.trans ((s.tensor (refl (ι V))).trans
    ((compRight a (b ⋆ c) V).trans ((compRight b c V).pre (a ⊡ ι V))))

/-- Tensor a pentagon on the left and expand its edges by the compositor. -/
def pentagonOnLeft (s : Cell (f ⋆ g) (a ⋆ b ⋆ c)) (V : MarkedFamily k I A B) :
    Cell (ι V ⊡ f ⋆ ι V ⊡ g) (ι V ⊡ a ⋆ ι V ⊡ b ⋆ ι V ⊡ c) :=
  (compLeft V f g).symm.trans (((refl (ι V)).tensor s).trans
    ((compLeft V a (b ⋆ c)).trans ((compLeft V b c).pre (ι V ⊡ a))))

end

/-- Express both paths in the pentagon with right-associated functor composition. -/
def pentagonFace (M : MarkedFamily k I A B) (N : MarkedFamily k I B C)
    (P : MarkedFamily k I C D) (Q : MarkedFamily k I D E) :
    Cell (α (M ⊠ N) P Q ⋆ α M N (P ⊠ Q))
      (α M N P ⊡ ι Q ⋆ α M (N ⊠ P) Q ⋆ ι M ⊡ α N P Q) :=
  (pentagon M N P Q).trans (assoc _ _ _)

end Cell
end CatLib.FiniteSemisimpleBimoduleCategory.MarkedFamily
