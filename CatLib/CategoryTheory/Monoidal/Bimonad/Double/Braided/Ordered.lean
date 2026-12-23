/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-23 18:52:45 +08:00
-/
module

public import CatLib.CategoryTheory.Monoidal.Bimonad.Double.Braided.Inclusions
public import CatLib.CategoryTheory.Monoidal.Bimonad.Double.FactorProducts

/-! # The canonical distributive law is right tensoring by the reversed product -/

@[expose] public section
noncomputable section
namespace CatLib.HopfDouble.Braided.Insert
open CategoryTheory MonoidalCategory Category
set_option backward.isDefEq.respectTransparency false
universe v u
variable {C : Type u} [Category.{v} C] [MonoidalCategory C]
open BraidedCategory
set_option maxHeartbeats 550000
open Bimonad
variable [BraidedCategory C]
open scoped MonObj ComonObj HopfObj Centralizer
variable [RigidCategory C] (A : C) [BimonObj A]
local notation "R" => RightAlgebra.action A
variable (p : Universal (𝟭 C) (RightAlgebra.action A).T.toFunctor)
local notation "P" => relative (T := Augmented.T (R)) (right p)
local notation "H" => Universal.obj p
local notation "D" => (𝟙_ C ⊗ A) ⊗ H
variable [RigidCategory (RightAlgebra.action A).T.Algebra]
local notation "c" => RightAlgebra.action_central A
local notation "e" => Comparison.i (Augmented.Central.comparison (c) (P))
local notation "B" => Augmented.Central.bialg (c) (P)

omit [BraidedCategory C] [RigidCategory C] in
theorem multiply {E V W : C} (m : E ⊗ E ⟶ E) (f : V ⟶ E) (g : W ⟶ E) (X : C) :
    (X ⊗ V) ◁ g ≫ (X ◁ f) ▷ E ≫ (α_ X E E).hom ≫ X ◁ m =
      (α_ X V W).hom ≫ X ◁ ((f ⊗ₘ g) ≫ m) := by
  rw [MonoidalCategory.tensorHom_def']
  monoidal

def remove : (D) ≅ A ⊗ H := (λ_ A) ▷ᵢ H

theorem compare (X : C) :
    (e).hom.app X = (α_ X A H).hom ≫ X ◁ (remove A p).inv := by
  erw [comparison (A := (R)) p,free]
  exact associator_naturality_middle _ _ _

def product : (D) ⊗ (D) ⟶ (D) := (B).toMonObj.mul

theorem forward (X : C) :
    (α_ X A H).hom ≫ X ◁ ((first A p ⊗ₘ second A p) ≫ product A p) =
    (α_ X A H).hom ≫ X ◁ (remove A p).inv := by
  have t := Relative.transport_product (e).hom
    ((P).map ((R).T.η.app ((R).T.obj X))) ((P).unit ((R).T.obj X))
  erw [Relative.product_forward,id_comp,first_spec A p,second_spec A p,compare] at t
  rw [← multiply]
  exact t.symm

theorem forward_product :
    (first A p ⊗ₘ second A p) ≫ product A p = (remove A p).inv := by
  have t := (cancel_epi _).mp (forward A p (𝟙_ C))
  apply (cancel_epi (λ_ _).hom).mp
  rw [← leftUnitor_naturality,← leftUnitor_naturality,t]

def omega : H ⊗ A ⟶ A ⊗ H :=
  (second A p ⊗ₘ first A p) ≫ product A p ≫ (remove A p).hom

theorem component (X : C) :
    ((P).omega X).hom = (α_ X H A).hom ≫ X ◁ omega A p ≫ (α_ X A H).inv := by
  have t := Relative.transport_product (e).hom
    ((P).unit ((R).T.obj (P X).obj)) ((P).map ((R).T.η.app X))
  erw [Relative.product_reverse,first_spec A p,second_spec A p,compare] at t
  have u : ((P).omega X).hom ≫ (α_ X A H).hom ≫ X ◁ (remove A p).inv =
      (α_ X H A).hom ≫ X ◁ ((second A p ⊗ₘ first A p) ≫ product A p) :=
    t.trans (multiply _ _ _ _)
  rw [omega,← assoc (second A p ⊗ₘ first A p),whiskerLeft_comp,← assoc,← assoc,← u]
  simp

instance invertible : IsIso (omega A p) := by
  have h := ((P).omega (𝟙_ C)).isIso_hom
  rw [component] at h
  have : IsIso ((𝟙_ C) ◁ omega A p) := by
    have := IsIso.of_isIso_comp_left (α_ _ _ _).hom
      ((𝟙_ C) ◁ omega A p ≫ (α_ _ _ _).inv)
    exact IsIso.of_isIso_comp_right _ (α_ _ _ _).inv
  have : IsIso ((λ_ _).hom ≫ omega A p) := by
    rw [← leftUnitor_naturality]
    infer_instance
  exact IsIso.of_isIso_comp_left (λ_ _).hom _

theorem inverse (X : C) :
    ((P).omega X).inv = (α_ X A H).hom ≫ X ◁ inv (omega A p) ≫ (α_ X H A).inv := by
  apply (cancel_epi ((P).omega X).hom).mp
  rw [Iso.hom_inv_id,component]
  simp

theorem lifted (M : (R).T.Algebra) :
    ((P).upstairs.obj M).a =
      (α_ M.A H A).hom ≫ M.A ◁ omega A p ≫ (α_ M.A A H).inv ≫ M.a ▷ H := by
  rw [Relative.upstairs_action,component,map,assoc,assoc]

def action : H ⊗ A ⟶ H :=
  omega A p ≫ ε[A] ▷ H ≫ (λ_ H).hom

theorem unit_action :
    ((P).upstairs.obj (𝟙_ (R).T.Algebra)).a ≫ (λ_ H).hom =
      (λ_ H).hom ▷ A ≫ action A p := by
  rw [lifted]
  change ((α_ (𝟙_ C) H A).hom ≫ (𝟙_ C) ◁ omega A p ≫ (α_ _ _ _).inv ≫
    ((𝟙_ C) ◁ ε[A] ≫ (ρ_ (𝟙_ C)).hom) ▷ H) ≫ _ = _
  unfold action
  monoidal

theorem coend : ∃ q : Universal (𝟭 (R).T.Algebra) (𝟭 (R).T.Algebra),
    ∃ (i : q.obj.A ≅ H), q.obj.a ≫ i.hom = i.hom ▷ A ≫ action A p :=
  ⟨moduleCoend (T := (R).T) (right p), λ_ H, unit_action A p⟩

end CatLib.HopfDouble.Braided.Insert
