/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-14 22:54:45 +08:00
-/
module

public import CatLib.TwoCategory.Modules.Relative.PentagonPoint
public import CatLib.TwoCategory.Modules.Relative.TransportUnitor

/-! # Balancing the two pentagon paths

Contract the shifted pair in each of the three possible positions.
Both composites transport that contraction to the same one on the
fully right-associated tensor.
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

local notation "ω" => M.pentagonPoint N P Q
local notation "f₁" => (M.pentagonShort N P Q).obj.toFunctor
local notation "f₂" => (M.pentagonLong N P Q).obj.toFunctor
variable (m : M.carrier) (n : N.carrier) (p : P.carrier) (q : Q.carrier)

section
variable {m m' : M.carrier} {n n' : N.carrier} {p p' : P.carrier} {q q' : Q.carrier}

/-- Propagate the action isomorphism of a pure input through the pairing on its left. -/
def leftStep (x : A) (f : x ⊙ₗ m ≅ m') (n : N.carrier) :
    x ⊙ₗ (mn m n) ≅ mn m' n :=
  (O M N).leftIso x m n ≪≫ ((T M N).first n).mapIso f

/-- Propagate the action isomorphism of a pure input through the pairing on its right. -/
def rightStep (x : C) (m : M.carrier) (g : n ⊙ᵣ x ≅ n') :
    (mn m n) ⊙ᵣ x ≅ mn m n' :=
  (O M N).rightIso m n x ≪≫ ((T M N).second m).mapIso g

/-- Transport the first balancing move around both sides of the pentagon. -/
theorem pentagonPoint_balance₁ (x : B) (f : m ⊙ᵣ x ≅ m') (g : x ⊙ₗ n ≅ n')
    (p : P.carrier) (q : Q.carrier) :
    (f₁).map (((T (M ⊠ N ⊠ P) Q).first q).map
      (((T (M ⊠ N) P).first p).map ((T M N).contract x f.inv g.hom))) ≫ ((ω) m n' p q).hom =
    ((ω) m' n p q).hom ≫ (f₂).map (((T (M ⊠ N ⊠ P) Q).first q).map
      (((T (M ⊠ N) P).first p).map ((T M N).contract x f.inv g.hom))) := by
  have s := (Transports.assocFirst (M ⊠ N) P Q ((T M N).contract x f.inv g.hom) p q).trans
    (Transports.assocBalance₁ M N (P ⊠ Q) x f g (pq p q))
  have t₁ := (Transports.assocBalance₁ M N P x f g p).pair (Transports.id (M := Q) (𝟙 q))
  have t₂ := Transports.assocBalance₁ M (N ⊠ P) Q x f (leftStep N P x g p) q
  have t₃ := Transports.balance
    (f := f) (f' := f) (g := leftStep (N ⊠ P) Q x (leftStep N P x g p) q)
    (g' := leftStep N (P ⊠ Q) x g (pq p q))
    (TransportsAction.idRight M x f.hom) (TransportsAction.assocLeft N P Q x g.hom p q)
  exact s.compare ((t₁.trans t₂).trans t₃)

/-- Transport the middle balancing move around both sides of the pentagon. -/
theorem pentagonPoint_balance₂ (x : C) (m : M.carrier) (g : n ⊙ᵣ x ≅ n') (h : x ⊙ₗ p ≅ p')
    (q : Q.carrier) :
    (f₁).map (((T (M ⊠ N ⊠ P) Q).first q).map
      ((T (M ⊠ N) P).contract x (rightStep M N x m g).inv h.hom)) ≫ ((ω) m n p' q).hom =
    ((ω) m n' p q).hom ≫ (f₂).map (((T (M ⊠ N ⊠ P) Q).first q).map
      ((T (M ⊠ N) P).contract x (rightStep M N x m g).inv h.hom)) := by
  have s := (Transports.assocBalance₁ (M ⊠ N) P Q x (rightStep M N x m g) h q).trans
    (Transports.assocBalance₂ M N (P ⊠ Q) x m g (leftStep P Q x h q))
  have t₁ := (Transports.assocBalance₂ M N P x m g h).pair (Transports.id (M := Q) (𝟙 q))
  have t₂ := Transports.assocMiddle M (N ⊠ P) Q m ((T N P).contract x g.inv h.hom) q
  have t₃ := (Transports.id (M := M) (𝟙 m)).pair (Transports.assocBalance₁ N P Q x g h q)
  exact s.compare ((t₁.trans t₂).trans t₃)

/-- Transport the last balancing move around both sides of the pentagon. -/
theorem pentagonPoint_balance₃ (x : D) (m : M.carrier) (n : N.carrier)
    (h : p ⊙ᵣ x ≅ p') (l : x ⊙ₗ q ≅ q') :
    (f₁).map ((T (M ⊠ N ⊠ P) Q).contract x (rightStep (M ⊠ N) P x (mn m n) h).inv l.hom) ≫
      ((ω) m n p q').hom =
    ((ω) m n p' q).hom ≫
      (f₂).map ((T (M ⊠ N ⊠ P) Q).contract x (rightStep (M ⊠ N) P x (mn m n) h).inv l.hom) := by
  have s := (Transports.assocBalance₂ (M ⊠ N) P Q x (mn m n) h l).trans
    (Transports.assocLast M N (P ⊠ Q) m n ((T P Q).contract x h.inv l.hom))
  have t₁ := Transports.balance
    (f := rightStep (M ⊠ N) P x (mn m n) h)
    (f' := rightStep M (N ⊠ P) x m (rightStep N P x n h)) (g := l) (g' := l)
    (TransportsAction.assocRight M N P x m n h.hom) (TransportsAction.idLeft Q x l.hom)
  have t₂ := Transports.assocBalance₂ M (N ⊠ P) Q x m (rightStep N P x n h) l
  have t₃ := (Transports.id (M := M) (𝟙 m)).pair (Transports.assocBalance₂ N P Q x n h l)
  exact s.compare ((t₁.trans t₂).trans t₃)

end

end CatLib.FiniteSemisimpleBimoduleCategory
