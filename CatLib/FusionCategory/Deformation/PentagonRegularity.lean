/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-12 15:22:05 +08:00
-/
module

public import CatLib.AlgebraicGeometry.SeparatingCoordinates
public import CatLib.FusionCategory.Deformation.MultifusionGauge

/-! # The differential of the pentagon on families of cochains -/

@[expose] public section
noncomputable section
open CategoryTheory MonoidalCategory
set_option backward.isDefEq.respectTransparency false

namespace CatLib.Affine.Parameters
variable {k B X T : Type*} [Field k] [CommRing B] [Algebra k B] {P : Parameters k B X T}
    {C : Type*} [Category* C] [Preadditive C] [Linear k C]
    {A D E : C}

/-- Composition of regular families, with the product rule. -/
theorem Regular.homComp [Module.Finite k (A ⟶ D)] {f : X → (A ⟶ D)} {df : T → (A ⟶ D)}
    {g : X → (D ⟶ E)} {dg : T → (D ⟶ E)} (h : P.Regular f df) (q : P.Regular g dg) :
    P.Regular (fun x => f x ≫ g x) (fun t => df t ≫ g P.base + f P.base ≫ dg t) :=
  h.bilinear q (CategoryTheory.Linear.comp _ _ _)

/-- A constant family with zero derivative. -/
theorem regular_const {V : Type*} [AddCommGroup V] [Module k V] (z : V) :
    P.Regular (fun _ => z) (fun _ => 0) := by
  intro f
  exact ⟨algebraMap k B (f z), by simp, by simp; intro; rfl⟩

variable [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C]
    {f : X → (A ⟶ D)} {df : T → (A ⟶ D)}

theorem Regular.whiskerLeft (h : P.Regular f df) (Z : C) :
    P.Regular (fun x => Z ◁ f x) (fun t => Z ◁ df t) :=
  h.linear ((tensorLeft Z).mapLinearMap k)

theorem Regular.whiskerRight (h : P.Regular f df) (Z : C) :
    P.Regular (fun x => f x ▷ Z) (fun t => df t ▷ Z) :=
  h.linear ((tensorRight Z).mapLinearMap k)

end CatLib.Affine.Parameters

namespace CatLib.DavydovYetter
open CatLib.Affine
variable {k B X T : Type*} [Field k] [CommRing B] [Algebra k B] {P : Parameters k B X T}
    {C : Type*} [Category* C] [MonoidalCategory C] [Preadditive C] [MonoidalPreadditive C]
    [Linear k C] [MonoidalLinear k C]

/-- Evaluation on a triple of objects as a linear map. -/
def evalThree (k : Type*) [Field k] [Linear k C] (U V W : C) :
    AssociatorCochain C →ₗ[k] ((U ⊗ V) ⊗ W ⟶ U ⊗ (V ⊗ W)) where
  toFun c := c.atTriple U V W
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- The derivative at the original associator of a family satisfying
the pentagon is a third cocycle. -/
theorem regular_pentagon [∀ A D : C, Module.Finite k (A ⟶ D)]
    {v : X → AssociatorCochain C} {d : T → AssociatorCochain C}
    (h : P.Regular v d) (hv : ∀ x, Pentagon C (v x))
    (base : ∀ U V W, (v P.base).atTriple U V W = (α_ U V W).hom) (t : T) :
    d₃ C k (d t) = 0 := by
  funext W A Y Z
  have reg (U V W : C) : P.Regular (fun x => (v x).atTriple U V W)
      (fun s => (d s).atTriple U V W) := h.linear (evalThree k U V W)
  have left := ((reg W A Y).whiskerRight Z).homComp
    ((reg W (A ⊗ Y) Z).homComp ((reg A Y Z).whiskerLeft W))
  have right := (reg (W ⊗ A) Y Z).homComp (reg W A (Y ⊗ Z))
  have e := congrFun (left.congr_derivative right fun x => hv x W A Y Z) t
  simp only [base, Preadditive.comp_add, ← add_assoc] at e
  exact sub_eq_zero.mpr e

end CatLib.DavydovYetter
