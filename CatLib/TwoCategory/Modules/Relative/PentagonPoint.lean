/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-14 22:53:14 +08:00
-/
module

public import CatLib.TwoCategory.Modules.Relative.TransportAssociator
public import CatLib.TwoCategory.Modules.Relative.TransportTensor

/-! # The two associativity paths on four bimodules

Compute the two composites around the pentagon on a pure quadruple and
compare them through the fully right-associated tensor.
-/

@[expose] public section
noncomputable section
namespace CatLib.FiniteSemisimpleBimoduleCategory
open CategoryTheory MonoidalCategory MonoidalOpposite Functor.LaxLeftLinear
open scoped MonoidalLeftAction MonoidalRightAction CategoryTheory.Prod
attribute [local instance] MonoidalLeftAction.monoidalOppositeLeftAction
set_option backward.isDefEq.respectTransparency false
set_option quotPrecheck false
set_option maxHeartbeats 2000000
universe u

variable {k : Type u} [Field k] [IsAlgClosed k] [CharZero k]
    {A B C D E : Type (u+1)}
    [Category.{u} A] [Category.{u} B] [Category.{u} C] [Category.{u} D] [Category.{u} E]
    [FusionCategory k A] [FusionCategory k B] [FusionCategory k C] [FusionCategory k D] [FusionCategory k E]
    (M : FiniteSemisimpleBimoduleCategory.{u+1,u} k A B)
    (N : FiniteSemisimpleBimoduleCategory.{u+1,u} k B C)
    (P : FiniteSemisimpleBimoduleCategory.{u+1,u} k C D)
    (Q : FiniteSemisimpleBimoduleCategory.{u+1,u} k D E)

local infixl:71 " ⊠ " => relativeProduct
local notation "T" M:max N:max => (relativeTensor M N).tensor.obj
local notation "O" M:max N:max => (relativeTensor M N).outer
local notation "a" M:max N:max P:max => (relativeAssociator M N P).hom
local notation "mn" m:max n:max => M.exterior N m n
local notation "np" n:max p:max => N.exterior P n p
local notation "pq" p:max q:max => P.exterior Q p q
local notation "L" m:max n:max p:max q:max => (M.fourGenerators N P Q).obj (((m,n),p),q)
local notation "R" m:max n:max p:max q:max =>
  M.exterior (N ⊠ (P ⊠ Q)) m (N.exterior (P ⊠ Q) n (P.exterior Q p q))
local notation "i₀" => (relativeAssociator M N P).hom
local notation "i₁" => (relativeAssociator N P Q).hom
local notation "AL" => tensorMap ((M ⊠ N ⊠ P).relativeTensor Q)
  ((M ⊠ (N ⊠ P)).relativeTensor Q) (i₀) (𝟙 Q)
local notation "AR" => tensorMap (M.relativeTensor (N ⊠ P ⊠ Q))
  (M.relativeTensor (N ⊠ (P ⊠ Q))) (𝟙 M) (i₁)

/-- The two-edge route from the fully left to the fully right bracketing. -/
def pentagonShort : M ⊠ N ⊠ P ⊠ Q ⟶ M ⊠ (N ⊠ (P ⊠ Q)) :=
  (a (M ⊠ N) P Q) ≫ (a M N (P ⊠ Q))

/-- The three-edge route first associates the left triple, then the whole
word, then the right triple. -/
def pentagonLong : M ⊠ N ⊠ P ⊠ Q ⟶ M ⊠ (N ⊠ (P ⊠ Q)) :=
  ((AL) ≫ (a M (N ⊠ P) Q)) ≫ (AR)

variable (m : M.carrier) (n : N.carrier) (p : P.carrier) (q : Q.carrier)

local notation "H" => M.pentagonShort N P Q
local notation "G" => M.pentagonLong N P Q

/-- The two-edge route on a pure tensor. -/
def pentagonShortPoint :
    (H).obj.toFunctor.obj (L m n p q) ≅ R m n p q :=
  compPoint (a (M ⊠ N) P Q) (a M N (P ⊠ Q))
    ((M ⊠ N).relativeAssociator_pure P Q (mn m n) p q)
    (M.relativeAssociator_pure N (P ⊠ Q) m n (pq p q))

/-- The three-edge route on a pure tensor. -/
def pentagonLongPoint :
    (G).obj.toFunctor.obj (L m n p q) ≅ R m n p q :=
  compPoint ((AL) ≫ (a M (N ⊠ P) Q)) (AR)
    (compPoint (AL) (a M (N ⊠ P) Q)
      (tensorPoint (i₀) (𝟙 Q) (M.relativeAssociator_pure N P m n p) (Iso.refl q))
      (M.relativeAssociator_pure (N ⊠ P) Q m (np n p) q))
    (tensorPoint (𝟙 M) (i₁) (Iso.refl m) (N.relativeAssociator_pure P Q n p q))

/-- Comparison of the two routes, in the direction from two edges to three. -/
def pentagonPoint :
    (H).obj.toFunctor.obj (L m n p q) ≅ (G).obj.toFunctor.obj (L m n p q) :=
  M.pentagonShortPoint N P Q m n p q ≪≫ (M.pentagonLongPoint N P Q m n p q).symm

local notation "ω" => M.pentagonPoint N P Q
local notation "f₁" => (M.pentagonShort N P Q).obj.toFunctor
local notation "f₂" => (M.pentagonLong N P Q).obj.toFunctor

variable {m n p q} {m' : M.carrier} {n' : N.carrier} {p' : P.carrier} {q' : Q.carrier}

/-- Naturality in the four input morphisms at once. -/
theorem pentagonPoint_naturality (f : m ⟶ m') (g : n ⟶ n') (h : p ⟶ p') (l : q ⟶ q') :
    (f₁).map ((T (M ⊠ N ⊠ P) Q).toFunctor.map
      ((T (M ⊠ N) P).toFunctor.map ((T M N).toFunctor.map (f ×ₘ g) ×ₘ h) ×ₘ l)) ≫
      ((ω) m' n' p' q').hom =
    ((ω) m n p q).hom ≫ (f₂).map ((T (M ⊠ N ⊠ P) Q).toFunctor.map
      ((T (M ⊠ N) P).toFunctor.map ((T M N).toFunctor.map (f ×ₘ g) ×ₘ h) ×ₘ l)) := by
  have s := (Transports.assoc (M ⊠ N) P Q ((T M N).toFunctor.map (f ×ₘ g)) h l).trans
    (Transports.assoc M N (P ⊠ Q) f g ((T P Q).toFunctor.map (h ×ₘ l)))
  have t := (((Transports.assoc M N P f g h).pair (Transports.id (M := Q) l)).trans
    (Transports.assoc M (N ⊠ P) Q f ((T N P).toFunctor.map (g ×ₘ h)) l)).trans
      ((Transports.id (M := M) f).pair (Transports.assoc N P Q g h l))
  exact s.compare t

end CatLib.FiniteSemisimpleBimoduleCategory
