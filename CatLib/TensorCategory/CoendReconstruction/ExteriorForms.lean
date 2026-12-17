/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-12 01:02:24 +08:00
-/
module

public import CatLib.HopfAlgebra.CoendCoalgebra
public import Mathlib.LinearAlgebra.Contraction

/-! # Extending multilinear forms on matrix coefficients

The coend relation lets a map of fibers move from a vector to its
covector. Iterating this lemma in independent variables identifies forms
on pairs of coefficients with linear maps out of a tensor product.
-/

@[expose] public section
noncomputable section
namespace CatLib.MatrixCoefficient
open CategoryTheory Limits Opposite Module
open scoped TensorProduct
set_option backward.isDefEq.respectTransparency false

universe u
variable {k : Type u} [Field k] {C D : Type*} [Category* C] [Category* D]
  (F : C ⥤ ModuleCat.{u} k) (G : D ⥤ ModuleCat.{u} k)
  [HasCoend (bifunctor F)] [HasCoend (bifunctor G)]
  {W : Type u} [AddCommGroup W] [Module k W]

/-- Extend balanced maps from individual fibers to the coefficient coend. -/
def descCoeff (p : ∀ X, Dual k (F.obj X) →ₗ[k] F.obj X →ₗ[k] W)
    (h : ∀ {X Y} (f : X ⟶ Y) (φ : Dual k (F.obj Y)) (x : F.obj X),
      p X ((F.map f).hom.dualMap φ) x = p Y φ ((F.map f).hom x)) :
    Coend F →ₗ[k] W :=
  (coend.desc (F := bifunctor F) (fun X => ModuleCat.ofHom (TensorProduct.lift (p X))) (by
    intro X Y f
    exact ModuleCat.hom_ext (TensorProduct.ext' fun φ x => h f φ x))).hom

@[simp] theorem descCoeff_apply (p : ∀ X, Dual k (F.obj X) →ₗ[k] F.obj X →ₗ[k] W)
    (h : ∀ {X Y} (f : X ⟶ Y) φ x, p X ((F.map f).hom.dualMap φ) x = p Y φ ((F.map f).hom x))
    (X : C) (φ : Dual k (F.obj X)) (x : F.obj X) :
    descCoeff F p h (coeff F X φ x) = p X φ x := by
  unfold descCoeff coeff
  rw [← LinearMap.comp_apply, ← ModuleCat.hom_comp, coend.ι_desc]
  rfl

/-- A balanced linear map on a pair of coefficient spaces before quotienting. -/
abbrev PairForm (W : Type u) [AddCommGroup W] [Module k W] :=
  ∀ (X : C) (Y : D), (Dual k (F.obj X) ⊗[k] F.obj X) →ₗ[k]
    (Dual k (G.obj Y) ⊗[k] G.obj Y) →ₗ[k] W

variable (p : PairForm F G W)

def BalancedLeft : Prop := ∀ {X X'} (f : X ⟶ X') (Y : D) φ x ψ y,
  p X Y (((F.map f).hom.dualMap φ) ⊗ₜ[k] x) (ψ ⊗ₜ[k] y) =
    p X' Y (φ ⊗ₜ[k] (F.map f).hom x) (ψ ⊗ₜ[k] y)

def BalancedRight : Prop := ∀ (X : C) {Y Y'} (f : Y ⟶ Y') φ x ψ y,
  p X Y (φ ⊗ₜ[k] x) (((G.map f).hom.dualMap ψ) ⊗ₜ[k] y) =
    p X Y' (φ ⊗ₜ[k] x) (ψ ⊗ₜ[k] (G.map f).hom y)

omit [HasCoend (bifunctor F)] [HasCoend (bifunctor G)] in
theorem balancedRight_curry (h : BalancedRight F G p) (X : C)
    (z : Dual k (F.obj X) ⊗[k] F.obj X) {Y Y' : D} (f : Y ⟶ Y') (ψ y) :
    (p X Y z) (((G.map f).hom.dualMap ψ) ⊗ₜ[k] y) =
      (p X Y' z) (ψ ⊗ₜ[k] (G.map f).hom y) := by
  induction z using TensorProduct.inductionOn with
  | tmul φ x => exact h X f φ x ψ y
  | add a b ha hb => simpa only [map_add, LinearMap.add_apply] using congrArg₂ (· + ·) ha hb

def descendAt (h : BalancedRight F G p) (X : C)
    (z : Dual k (F.obj X) ⊗[k] F.obj X) : Coend G →ₗ[k] W :=
  descCoeff G (fun Y => TensorProduct.curry (p X Y z)) (balancedRight_curry F G p h X z)

omit [HasCoend (bifunctor F)] in
theorem descendAt_coeff (h : BalancedRight F G p) (X : C) (z) (Y : D) (ψ y) :
    descendAt F G p h X z (coeff G Y ψ y) = p X Y z (ψ ⊗ₜ[k] y) :=
  descCoeff_apply G _ (balancedRight_curry F G p h X z) Y ψ y

/-- Descend the second coefficient, keeping the first fiber fixed. -/
def descendRight (h : BalancedRight F G p) (X : C) :
    (Dual k (F.obj X) ⊗[k] F.obj X) →ₗ[k] Coend G →ₗ[k] W where
  toFun := descendAt F G p h X
  map_add' a b := linear_ext G (fun Y ψ y => by simp [descendAt_coeff])
  map_smul' r a := linear_ext G (fun Y ψ y => by simp [descendAt_coeff])

omit [HasCoend (bifunctor F)] in
@[simp] theorem descendRight_coeff (h : BalancedRight F G p) (X : C) (w) (Y : D) (ψ y) :
    descendRight F G p h X w (coeff G Y ψ y) = p X Y w (ψ ⊗ₜ[k] y) :=
  descendAt_coeff F G p h X w Y ψ y

omit [HasCoend (bifunctor F)] in
theorem descended_balance (hl : BalancedLeft F G p) (hr : BalancedRight F G p)
    {X X' : C} (f : X ⟶ X') (φ x) :
    descendRight F G p hr X (((F.map f).hom.dualMap φ) ⊗ₜ[k] x) =
      descendRight F G p hr X' (φ ⊗ₜ[k] (F.map f).hom x) :=
  linear_ext G (fun Y ψ y => by simp only [descendRight_coeff]; exact hl f Y φ x ψ y)

/-- The linear map on the tensor product of the two coends. -/
def descPair (hl : BalancedLeft F G p) (hr : BalancedRight F G p) :
    Coend F ⊗[k] Coend G →ₗ[k] W :=
  TensorProduct.lift (descCoeff F (fun X => TensorProduct.curry (descendRight F G p hr X))
    (descended_balance F G p hl hr))

@[simp] theorem descPair_coeff (hl : BalancedLeft F G p) (hr : BalancedRight F G p)
    (X : C) (φ x) (Y : D) (ψ y) :
    descPair F G p hl hr (coeff F X φ x ⊗ₜ[k] coeff G Y ψ y) =
      p X Y (φ ⊗ₜ[k] x) (ψ ⊗ₜ[k] y) := by
  unfold descPair
  rw [TensorProduct.lift.tmul, descCoeff_apply F _ (descended_balance F G p hl hr), TensorProduct.curry_apply, descendRight_coeff]

end CatLib.MatrixCoefficient
