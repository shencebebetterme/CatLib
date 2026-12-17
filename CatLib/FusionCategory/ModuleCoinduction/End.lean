/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-15 14:22:50 +08:00
-/
module

public import Mathlib.Analysis.Complex.Polynomial.Basic
public import CatLib.FusionCategory.Center.CentralEnd
public import CatLib.TensorCategory.Module.RigidLineator
public import CatLib.TensorCategory.Module.BimoduleFunctors

/-! # Coinduction of a functor between left module categories

For a linear functor F, the object I(F)(m) represents families of maps
X ⊙ n ⟶ F(X ⊙ m) natural in X. As the acting fusion category is split,
the representing end is a finite biproduct indexed by simple classes.
-/

@[expose] public section
noncomputable section
namespace CatLib.ModuleCoinduction
open CategoryTheory MonoidalCategory MonoidalLeftAction Limits
open Functor.LaxLeftLinear
open scoped MonoidalLeftAction Classical
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 650000
attribute [local instance] Abelian.hasFiniteBiproducts

variable (C : Type*) [Category* C] [FusionCategory ℂ C] [Fintype (SimpleClass C)]
  {M N : Type*} [Category* M] [Category* N] [Abelian M] [Abelian N] [Linear ℂ M] [Linear ℂ N]
  [MonoidalLeftAction C M] [MonoidalLeftAction C N]
  [LinearModuleCategory C M ℂ] [LinearModuleCategory C N ℂ]
  (F : M ⥤ N) [F.Additive] [F.Linear ℂ]

def term (m : M) (i : SimpleClass C) := (ᘁi.rep : C) ⊙ₗ F.obj (i.rep ⊙ₗ m)

abbrev obj (m : M) := ⨁ term C F m

local instance additive_action {P : Type*} [Category* P] [Abelian P] [Linear ℂ P]
    [MonoidalLeftAction C P] [LinearModuleCategory C P ℂ] (m : P) :
    (actionRight C m).Additive := Functor.additive_of_preserves_binary_products _

def equiv (m : M) (n : N) :
    (n ⟶ obj C F m) ≃ (actionRight C n ⟶ actionRight C m ⋙ F) := by
  let e : (n ⟶ obj C F m) ≃ (∀ i, n ⟶ term C F m i) := {
    toFun := fun f i => f ≫ biproduct.π (term C F m) i
    invFun := fun f => biproduct.lift f
    left_inv := fun _ => by ext; simp
    right_inv := fun _ => by funext; simp }
  exact e.trans ((Equiv.piCongrRight (fun i : SimpleClass C =>
    ((actionDualAdjunction N (ᘁi.rep) i.rep).homEquiv n (F.obj (i.rep ⊙ₗ m))).symm)).trans
      (FusionCenter.natTransSimpleEquiv ℂ (actionRight C n) (actionRight C m ⋙ F)).symm)

theorem equiv_rep (m : M) {n : N} (f : n ⟶ obj C F m) (i : SimpleClass C) :
    (equiv C F m n f).app i.rep =
      ((actionDualAdjunction N (ᘁi.rep) i.rep).homEquiv _ _).symm
        (f ≫ biproduct.π (term C F m) i) := by
  exact congrFun ((FusionCenter.natTransSimpleEquiv ℂ (actionRight C n)
    (actionRight C m ⋙ F)).apply_symm_apply (fun j : SimpleClass C =>
      ((actionDualAdjunction N (ᘁj.rep) j.rep).homEquiv n (F.obj (j.rep ⊙ₗ m))).symm
        (f ≫ biproduct.π (term C F m) j))) i

def ev (m : M) (X : C) : X ⊙ₗ obj C F m ⟶ F.obj (X ⊙ₗ m) :=
  (equiv C F m _ (𝟙 _)).app X

@[reassoc] theorem ev_nat (m : M) {X Y : C} (f : X ⟶ Y) :
    f ⊵ₗ obj C F m ≫ ev C F m Y = ev C F m X ≫ F.map (f ⊵ₗ m) :=
  (equiv C F m _ (𝟙 _)).naturality f

theorem app (m : M) {n : N} (f : n ⟶ obj C F m) (X : C) :
    (equiv C F m n f).app X = X ⊴ₗ f ≫ ev C F m X := by
  let t : actionRight C n ⟶ actionRight C m ⋙ F :=
    ⟨fun Y => Y ⊴ₗ f ≫ ev C F m Y,by
      intro Y Z g
      change g ⊵ₗ n ≫ Z ⊴ₗ f ≫ ev C F m Z = (Y ⊴ₗ f ≫ ev C F m Y) ≫ F.map (g ⊵ₗ m)
      rw [← action_exchange_assoc,ev_nat,Category.assoc]⟩
  have h : equiv C F m n f = t := by
    apply (FusionCenter.natTransSimpleEquiv ℂ (actionRight C n) (actionRight C m ⋙ F)).injective
    funext i
    change (equiv C F m n f).app i.rep = i.rep ⊴ₗ f ≫ (equiv C F m _ (𝟙 _)).app i.rep
    rw [equiv_rep,equiv_rep,Category.id_comp,Adjunction.homEquiv_naturality_left_symm]
    rfl
  exact congrArg (fun a => a.app X) h

theorem ext {m : M} {n : N} {f g : n ⟶ obj C F m}
    (h : ∀ X : C, X ⊴ₗ f ≫ ev C F m X = X ⊴ₗ g ≫ ev C F m X) : f = g := by
  apply (equiv C F m n).injective
  ext X
  rw [app,app,h]

def lift {m : M} {n : N} (t : ∀ X : C, X ⊙ₗ n ⟶ F.obj (X ⊙ₗ m))
    (h : ∀ {X Y : C} (f : X ⟶ Y), f ⊵ₗ n ≫ t Y = t X ≫ F.map (f ⊵ₗ m)) :
    n ⟶ obj C F m := (equiv C F m n).symm ⟨t,fun _ _ g => h g⟩

@[reassoc] theorem lift_ev {m : M} {n : N} (t : ∀ X : C, X ⊙ₗ n ⟶ F.obj (X ⊙ₗ m))
    (h : ∀ {X Y : C} (f : X ⟶ Y), f ⊵ₗ n ≫ t Y = t X ≫ F.map (f ⊵ₗ m)) (X : C) :
    X ⊴ₗ lift C F t h ≫ ev C F m X = t X := by
  rw [← app,lift,Equiv.apply_symm_apply]

def map {m n : M} (f : m ⟶ n) : obj C F m ⟶ obj C F n :=
  lift C F (fun X => ev C F m X ≫ F.map (X ⊴ₗ f)) (by
    intro X Y a
    rw [ev_nat_assoc,Category.assoc,← F.map_comp,← F.map_comp,action_exchange])

@[reassoc] theorem map_ev' {m n : M} (f : m ⟶ n) (X : C) :
    X ⊴ₗ map C F f ≫ ev C F n X = ev C F m X ≫ F.map (X ⊴ₗ f) := by
  unfold map
  rw [← app,lift,Equiv.apply_symm_apply]

def functor : M ⥤ N where
  obj := obj C F
  map := map C F
  map_id m := by
    apply ext C F
    intro X
    simp only [map_ev',actionHomRight_id,F.map_id,Category.comp_id,Category.id_comp]
  map_comp f g := by
    apply ext C F
    intro X
    simp only [actionHomRight_comp,map_ev',Category.assoc,map_ev'_assoc,F.map_comp]

@[reassoc] theorem map_ev {m n : M} (f : m ⟶ n) (X : C) :
    X ⊴ₗ (functor C F).map f ≫ ev C F n X = ev C F m X ≫ F.map (X ⊴ₗ f) :=
  map_ev' C F f X

end CatLib.ModuleCoinduction
