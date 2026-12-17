/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-14 22:51:29 +08:00
-/
module

public import CatLib.TwoCategory.Modules.Relative.Transport
public import CatLib.TwoCategory.Modules.Relative.Constraints
public import CatLib.TensorCategory.Module.BalancedComposition

/-! # Transport through the associator

The pure comparison transports each of the three component arrows,
the two balancing moves and the two outer lineators. The formulas permit
additional reindexing maps on either side of the actions so that they
apply to composite inputs of any length.
-/

@[expose] public section
noncomputable section
namespace CatLib.FiniteSemisimpleBimoduleCategory
open CategoryTheory MonoidalCategory MonoidalOpposite Functor.LaxLeftLinear
open scoped MonoidalLeftAction MonoidalRightAction CategoryTheory.Prod
attribute [local instance] MonoidalLeftAction.monoidalOppositeLeftAction
set_option backward.isDefEq.respectTransparency false
set_option quotPrecheck false
set_option maxHeartbeats 1400000
universe u

variable {k : Type u} [Field k] [IsAlgClosed k] [CharZero k]
    {A B C D : Type (u+1)}
    [Category.{u} A] [Category.{u} B] [Category.{u} C] [Category.{u} D]
    [FusionCategory k A] [FusionCategory k B] [FusionCategory k C] [FusionCategory k D]
    (M : FiniteSemisimpleBimoduleCategory.{u+1,u} k A B)
    (N : FiniteSemisimpleBimoduleCategory.{u+1,u} k B C)
    (P : FiniteSemisimpleBimoduleCategory.{u+1,u} k C D)
    {m m' : M.carrier} {n n' : N.carrier} {p p' : P.carrier}

local notation "U" => (M.relativeTensor N).tensor.obj
local notation "V" => ((M.relativeProduct N).relativeTensor P).tensor.obj
local notation "W" => (N.relativeTensor P).tensor.obj
local notation "S" => (M.relativeTensor (N.relativeProduct P)).tensor.obj
local notation "u₀" => (M.relativeTensor N).outer
local notation "v₀" => ((M.relativeProduct N).relativeTensor P).outer
local notation "w₀" => (N.relativeTensor P).outer
local notation "s₀" => (M.relativeTensor (N.relativeProduct P)).outer
local notation "mn" m:max n:max => M.exterior N m n
local notation "np" n:max p:max => N.exterior P n p
local notation "F" => (M.relativeAssociator N P).hom
local notation "J" => (M.relativeAssociator N P).hom.obj.toFunctor
local notation "a" => M.relativeAssociator_pure N P
local notation "ha" => M.relativeAssociator_isReassociation N P

/-- Transport an arrow simultaneously in all three variables. -/
theorem Transports.assoc (f : m ⟶ m') (g : n ⟶ n') (h : p ⟶ p') :
    Transports (F) ((a) m n p) ((a) m' n' p')
      ((V).toFunctor.map ((U).toFunctor.map (f ×ₘ g) ×ₘ h))
      ((S).toFunctor.map (f ×ₘ (W).toFunctor.map (g ×ₘ h))) :=
  (M.relativeAssociatorIso N P).hom.naturality (f ×ₘ (g ×ₘ h))

theorem Transports.assocFirst (f : m ⟶ m') (n : N.carrier) (p : P.carrier) :
    Transports (F) ((a) m n p) ((a) m' n p)
      (((V).first p).map (((U).first n).map f)) (((S).first (np n p)).map f) := by
  have h := Transports.assoc M N P f (𝟙 n) (𝟙 p)
  rw [show (𝟙 n ×ₘ 𝟙 p) = 𝟙 (n,p) from rfl, (W).toFunctor.map_id] at h
  exact h

theorem Transports.assocMiddle (m : M.carrier) (g : n ⟶ n') (p : P.carrier) :
    Transports (F) ((a) m n p) ((a) m n' p)
      (((V).first p).map (((U).second m).map g))
      (((S).second m).map (((W).first p).map g)) :=
  Transports.assoc M N P (𝟙 m) g (𝟙 p)

theorem Transports.assocLast (m : M.carrier) (n : N.carrier) (h : p ⟶ p') :
    Transports (F) ((a) m n p) ((a) m n p')
      (((V).second (mn m n)).map h) (((S).second m).map (((W).second n).map h)) := by
  have t := Transports.assoc M N P (𝟙 m) (𝟙 n) h
  rw [show (𝟙 m ×ₘ 𝟙 n) = 𝟙 (m,n) from rfl, (U).toFunctor.map_id] at t
  exact t

theorem Transports.assocBalance₁Core (x : B) (m : M.carrier) (n : N.carrier) (p : P.carrier) :
    Transports (F) ((a) (m ⊙ᵣ x) n p) ((a) m (x ⊙ₗ n) p)
      (((V).first p).map ((U).balance m x n).hom)
      (((S).balance m x (np n p)).hom ≫ ((S).second m).map ((w₀).leftIso x n p).hom) :=
  (ha).balance₁ x m n p

theorem Transports.assocBalance₂Core (x : C) (m : M.carrier) (n : N.carrier) (p : P.carrier) :
    Transports (F) ((a) m (n ⊙ᵣ x) p) ((a) m n (x ⊙ₗ p))
      (((V).first p).map ((u₀).rightIso m n x).inv ≫ ((V).balance (mn m n) x p).hom)
      (((S).second m).map ((W).balance n x p).hom) := by
  unfold Transports
  rw [Functor.map_comp, Category.assoc]
  exact (ha).balance₂ x m n p

/-- Transport a reindexed balance across the first interior action. -/
theorem Transports.assocBalance₁ (x : B) (f : m ⊙ᵣ x ≅ m') (g : x ⊙ₗ n ≅ n') (p : P.carrier) :
    Transports (F) ((a) m' n p) ((a) m n' p)
      (((V).first p).map ((U).contract x f.inv g.hom))
      ((S).contract x f.inv (((w₀).leftIso x n p).hom ≫ ((W).first p).map g.hom)) := by
  have t := (Transports.assocFirst M N P f.inv n p).comp
    ((Transports.assocBalance₁Core M N P x m n p).comp (Transports.assocMiddle M N P m g.hom p))
  rw [Category.assoc] at t
  unfold BalancedBifunctor.contract
  rw [((V).first p).map_comp, ((V).first p).map_comp]
  change Transports _ _ _ _ (_ ≫ _ ≫ ((S).second m).map _)
  rw [((S).second m).map_comp]
  exact t

/-- Transport a reindexed balance across the second interior action. -/
theorem Transports.assocBalance₂ (x : C) (m : M.carrier) (g : n ⊙ᵣ x ≅ n') (h : x ⊙ₗ p ≅ p') :
    Transports (F) ((a) m n' p) ((a) m n p')
      ((V).contract x (((U).second m).map g.inv ≫ ((u₀).rightIso m n x).inv) h.hom)
      (((S).second m).map ((W).contract x g.inv h.hom)) := by
  have t := (Transports.assocMiddle M N P m g.inv p).comp
    ((Transports.assocBalance₂Core M N P x m n p).comp (Transports.assocLast M N P m n h.hom))
  rw [Category.assoc] at t
  unfold BalancedBifunctor.contract
  rw [((S).second m).map_comp, ((S).second m).map_comp]
  change Transports _ _ _ (((V).first p).map _ ≫ _ ≫ _) _
  rw [((V).first p).map_comp, Category.assoc]
  exact t

theorem TransportsAction.assocLeftCore (x : A) (m : M.carrier) (n : N.carrier) (p : P.carrier) :
    TransportsAction (F) x ((a) m n p) ((a) (x ⊙ₗ m) n p)
      (((v₀).leftIso x (mn m n) p).hom ≫ ((V).first p).map ((u₀).leftIso x m n).hom)
      ((s₀).leftIso x m (np n p)).hom := by
  unfold TransportsAction
  rw [Functor.map_comp, Category.assoc, ← Category.assoc (μₗ (J) x _)]
  exact (ha).left x m n p

theorem TransportsAction.assocRightCore (x : D) (m : M.carrier) (n : N.carrier) (p : P.carrier) :
    TransportsAction (F) (mop x) ((a) m n p) ((a) m n (p ⊙ᵣ x))
      ((v₀).rightIso (mn m n) p x).hom
      (((s₀).rightIso m (np n p) x).hom ≫ ((S).second m).map ((w₀).rightIso n p x).hom) := by
  unfold TransportsAction
  rw [← Category.assoc]
  exact (ha).right x m n p

/-- Transport the reindexed left action. -/
theorem TransportsAction.assocLeft (x : A) (f : x ⊙ₗ m ⟶ m') (n : N.carrier) (p : P.carrier) :
    TransportsAction (F) x ((a) m n p) ((a) m' n p)
      (((v₀).leftIso x (mn m n) p).hom ≫ ((V).first p).map
        (((u₀).leftIso x m n).hom ≫ ((U).first n).map f))
      (((s₀).leftIso x m (np n p)).hom ≫ ((S).first (np n p)).map f) := by
  rw [Functor.map_comp, ← Category.assoc]
  exact (TransportsAction.assocLeftCore M N P x m n p).comp (Transports.assocFirst M N P f n p)

/-- Transport the reindexed right action. -/
theorem TransportsAction.assocRight (x : D) (m : M.carrier) (n : N.carrier) (h : p ⊙ᵣ x ⟶ p') :
    TransportsAction (F) (mop x) ((a) m n p) ((a) m n p')
      (((v₀).rightIso (mn m n) p x).hom ≫ ((V).second (mn m n)).map h)
      (((s₀).rightIso m (np n p) x).hom ≫ ((S).second m).map
        (((w₀).rightIso n p x).hom ≫ ((W).second n).map h)) := by
  rw [Functor.map_comp, ← Category.assoc]
  exact (TransportsAction.assocRightCore M N P x m n p).comp (Transports.assocLast M N P m n h)

end CatLib.FiniteSemisimpleBimoduleCategory
