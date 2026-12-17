/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-14 22:55:20 +08:00
-/
module

public import CatLib.TwoCategory.Modules.Relative.PentagonPoint
public import CatLib.TwoCategory.Modules.Relative.TransportUnitor

/-! # The pentagon comparison intertwines both outer actions -/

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

local notation "J" => M.fourGenerators N P Q

/-- Both routes transport the exterior left lineator to the same lineator. -/
theorem pentagonPoint_left (x : A) :
    μₗ (f₁) x (L m n p q) ≫ (f₁).map ((J).leftIso x (((m,n),p),q)).hom ≫
      ((ω) (x ⊙ₗ m) n p q).hom =
    x ⊴ₗ ((ω) m n p q).hom ≫ μₗ (f₂) x (L m n p q) ≫ (f₂).map ((J).leftIso x (((m,n),p),q)).hom := by
  let f := 𝟙 (x ⊙ₗ m)
  have s₁ := TransportsAction.assocLeft (M ⊠ N) P Q x
    (((O M N).leftIso x m n).hom ≫ ((T M N).first n).map f) p q
  have s₂ := TransportsAction.assocLeft M N (P ⊠ Q) x f n (pq p q)
  have t₁ := (TransportsAction.assocLeft M N P x f n p).pairLeft (G := 𝟙 Q) (Iso.refl q)
  have t₂ := TransportsAction.assocLeft M (N ⊠ P) Q x f (np n p) q
  have t₃ := (TransportsAction.idLeft M x f).pairLeft (G := a N P Q)
    (N.relativeAssociator_pure P Q n p q)
  exact (s₁.trans s₂ rfl).compare ((t₁.trans t₂ rfl).trans t₃ rfl)

/-- Both routes transport the exterior right lineator to the same lineator. -/
theorem pentagonPoint_right (x : E) :
    μₗ (f₁) (mop x) (L m n p q) ≫ (f₁).map ((J).rightIso (((m,n),p),q) x).hom ≫
      ((ω) m n p (q ⊙ᵣ x)).hom =
    ((ω) m n p q).hom ⊵ᵣ x ≫ μₗ (f₂) (mop x) (L m n p q) ≫
      (f₂).map ((J).rightIso (((m,n),p),q) x).hom := by
  let h := 𝟙 (q ⊙ᵣ x)
  have s₁ := TransportsAction.assocRight (M ⊠ N) P Q x (mn m n) p h
  have s₂ := TransportsAction.assocRight M N (P ⊠ Q) x m n
    (((O P Q).rightIso p q x).hom ≫ ((T P Q).second p).map h)
  have t₁ := TransportsAction.pairRight (F := a M N P)
    (M.relativeAssociator_pure N P m n p) (TransportsAction.idRight Q x h)
  have t₂ := TransportsAction.assocRight M (N ⊠ P) Q x m (np n p) h
  have t₃ := TransportsAction.pairRight (F := 𝟙 M) (Iso.refl m)
    (TransportsAction.assocRight N P Q x n p h)
  have w := (s₁.trans s₂ rfl).compare ((t₁.trans t₂ rfl).trans t₃ rfl)
  dsimp only [h] at w
  erw [((T (M ⊠ N ⊠ P) Q).second _).map_id, Category.comp_id] at w
  exact w

end CatLib.FiniteSemisimpleBimoduleCategory
