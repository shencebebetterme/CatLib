/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-14 22:53:47 +08:00
-/
module

public import CatLib.TwoCategory.Modules.Relative.Transport
public import CatLib.TwoCategory.Modules.Relative.Constraints

/-! # Transport through the unitors

The two unitors send exterior tensors to the ordinary left and right
actions. The formulas below record their effect on all arrows, balancing
moves and outer actions.
-/

@[expose] public section
noncomputable section
namespace CatLib.FiniteSemisimpleBimoduleCategory
open CategoryTheory MonoidalCategory MonoidalOpposite
open Functor.LaxLeftLinear Functor.OplaxLeftLinear
open scoped MonoidalLeftAction MonoidalRightAction CategoryTheory.Prod
attribute [local instance] MonoidalLeftAction.monoidalOppositeLeftAction
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1300000
set_option quotPrecheck false
universe u v

section
variable {k : Type*} [Field k] {C D : Type*} [Category.{v} C] [Category.{v} D]
    [FusionCategory k C] [FusionCategory k D]
    (M : FiniteSemisimpleBimoduleCategory.{u,v} k C D)
    {m m' : M.carrier}

theorem TransportsAction.idLeft (x : C) (f : x ⊙ₗ m ⟶ m') :
    TransportsAction (𝟙 M) x (Iso.refl m) (Iso.refl m') f f := by
  change 𝟙 _ ≫ f ≫ 𝟙 _ = x ⊴ₗ 𝟙 _ ≫ f
  simp

theorem TransportsAction.idRight (y : D) (g : m ⊙ᵣ y ⟶ m') :
    TransportsAction (𝟙 M) (mop y) (Iso.refl m) (Iso.refl m') g g := by
  change 𝟙 _ ≫ g ≫ 𝟙 _ = 𝟙 _ ⊵ᵣ y ≫ g
  simp

variable {M} {N : FiniteSemisimpleBimoduleCategory.{u,v} k C D}
    {n n' p p' : N.carrier} {F : M ⟶ N}
    {a : F.obj.toFunctor.obj m ≅ n} {b : F.obj.toFunctor.obj m' ≅ n'}

/-- Change both output points along a commuting square. -/
theorem Transports.post {f : m ⟶ m'} {g : n ⟶ n'} (t : Transports F a b f g)
    (i : n ≅ p) (j : n' ≅ p') {h : p ⟶ p'} (e : g ≫ j.hom = i.hom ≫ h) :
    Transports F (a ≪≫ i) (b ≪≫ j) f h := by
  unfold Transports at *
  rw [Iso.trans_hom, Iso.trans_hom, ← Category.assoc, t, Category.assoc, e, Category.assoc]

theorem TransportsAction.post {A : Type*} [Category* A] [MonoidalCategory A]
    [MonoidalLeftAction A M.carrier] [MonoidalLeftAction A N.carrier] [F.obj.toFunctor.LeftLinear A]
    {x : A} {f : x ⊙ₗ m ⟶ m'} {g : x ⊙ₗ n ⟶ n'} (t : TransportsAction F x a b f g)
    (i : n ≅ p) (j : n' ≅ p') {h : x ⊙ₗ p ⟶ p'} (e : g ≫ j.hom = x ⊴ₗ i.hom ≫ h) :
    TransportsAction F x (a ≪≫ i) (b ≪≫ j) f h := by
  unfold TransportsAction at *
  rw [Iso.trans_hom, Iso.trans_hom, reassoc_of% t, e, MonoidalLeftAction.actionHomRight_comp,
    Category.assoc]

end

variable {k : Type u} [Field k] [IsAlgClosed k] [CharZero k]
    {C D : Type (u+1)} [Category.{u} C] [Category.{u} D] [FusionCategory k C] [FusionCategory k D]
    (M : FiniteSemisimpleBimoduleCategory.{u+1,u} k C D)
    {m m' : M.carrier} {c c' : C} {d d' : D}

local notation "R" => MonoidalRightAction.actionRight M.carrier
section Left
local notation "T" => (regular k C).relativeTensor M
local notation "F" => M.relativeLeftUnitor.hom
local notation "a" => M.relativeLeftUnitor_pure

theorem Transports.leftUnitor (f : c ⟶ c') (g : m ⟶ m') :
    Transports (F) ((a) c m) ((a) c' m') ((T).tensor.obj.toFunctor.map (f ×ₘ g)) (f ⊙ₗₘ g) :=
  M.relativeLeftUnitorIso.hom.hom.naturality (f ×ₘ g)

theorem Transports.leftUnitorBalance (x y : C) (m : M.carrier) :
    Transports (F) ((a) (x ⊗ y) m) ((a) x (y ⊙ₗ m))
      ((T).tensor.obj.balance x y m).hom (αₗ x y m).hom :=
  M.relativeLeftUnitorIso.hom.comm x y m

theorem TransportsAction.leftUnitorLeft (x y : C) (m : M.carrier) :
    TransportsAction (F) x ((a) y m) ((a) (x ⊗ y) m)
      ((T).outer.leftIso x y m).hom (αₗ x y m).inv := by
  unfold TransportsAction
  rw [← Category.assoc]
  exact M.relativeLeftUnitor_linear.left x y m

theorem TransportsAction.leftUnitorRight (x : C) (m : M.carrier) (y : D) :
    TransportsAction (F) (mop y) ((a) x m) ((a) x (m ⊙ᵣ y))
      ((T).outer.rightIso x m y).hom (δₗ (R y) x m) := by
  unfold TransportsAction
  rw [← Category.assoc]
  exact M.relativeLeftUnitor_linear.right y x m

end Left

section Right
local notation "T" => M.relativeTensor (regular k D)
local notation "F" => M.relativeRightUnitor.hom
local notation "a" => M.relativeRightUnitor_pure

theorem Transports.rightUnitor (f : m ⟶ m') (g : d ⟶ d') :
    Transports (F) ((a) m d) ((a) m' d') ((T).tensor.obj.toFunctor.map (f ×ₘ g)) (f ⊙ᵣₘ g) :=
  M.relativeRightUnitorIso.hom.hom.naturality (f ×ₘ g)

theorem Transports.rightUnitorBalance (m : M.carrier) (x y : D) :
    Transports (F) ((a) (m ⊙ᵣ x) y) ((a) m (x ⊗ y))
      ((T).tensor.obj.balance m x y).hom (αᵣ m x y).inv :=
  M.relativeRightUnitorIso.hom.comm m x y

theorem TransportsAction.rightUnitorLeft (x : C) (m : M.carrier) (y : D) :
    TransportsAction (F) x ((a) m y) ((a) (x ⊙ₗ m) y)
      ((T).outer.leftIso x m y).hom (μₗ (R y) x m) := by
  unfold TransportsAction
  rw [← Category.assoc]
  exact M.relativeRightUnitor_linear.left x m y

theorem TransportsAction.rightUnitorRight (m : M.carrier) (x y : D) :
    TransportsAction (F) (mop y) ((a) m x) ((a) m (x ⊗ y))
      ((T).outer.rightIso m x y).hom (αᵣ m x y).inv := by
  unfold TransportsAction
  rw [← Category.assoc]
  exact M.relativeRightUnitor_linear.right y m x

end Right
end CatLib.FiniteSemisimpleBimoduleCategory
