/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-10 23:41:41 +08:00
-/
module

public import CatLib.TensorCategory.Module.AlgebraTensor
public import Mathlib.CategoryTheory.Monoidal.Center
public import Mathlib.CategoryTheory.Monoidal.CommMon_

/-! # Modules over a commutative central algebra

A lift of an algebra `A` to a commutative algebra in `Z(C)` amounts to a
half-braiding `c_X : A ⊗ X ≅ X ⊗ A` compatible with its unit and product.
The induced left action on a right module `M` is `c_M ≫ ρ_M`.
This only uses the crossings involving `A`, so `C` need not be braided.
-/

@[expose] public section
noncomputable section
namespace CatLib
open CategoryTheory MonoidalCategory MonObj Limits
set_option backward.isDefEq.respectTransparency false

variable {C : Type*} [Category* C] [MonoidalCategory C]

/-- A commutative central structure on the given algebra object `A`.
All three identities use the existing multiplication and unit in `C`. -/
class CentralMonObj (A : C) [MonObj A] where
  /-- The central crossing `A ⊗ X ≅ X ⊗ A`. -/
  half : HalfBraiding A
  /-- The unit `𝟙 ⟶ A` is central. -/
  one (X : C) : η[A] ▷ X ≫ (half.β X).hom =
    ((λ_ X).hom ≫ (ρ_ X).inv) ≫ X ◁ η[A]
  /-- Multiplication `A ⊗ A ⟶ A` intertwines the product crossing. -/
  mul (X : C) : μ[A] ▷ X ≫ (half.β X).hom =
    ((α_ A A X).hom ≫ A ◁ (half.β X).hom ≫ (α_ A X A).inv ≫
      (half.β X).hom ▷ A ≫ (α_ X A A).hom) ≫ X ◁ μ[A]
  /-- Commutativity is tested against the chosen crossing of `A` with itself. -/
  comm : (half.β A).hom ≫ μ[A] = μ[A]

namespace CentralMonObj

attribute [reassoc] one mul

/-- Agreement on the underlying crossing maps determines the central structure. -/
theorem ext_half {A : C} [MonObj A] {c d : CentralMonObj A}
    (e : ∀ X : C, (c.half.β X).hom = (d.half.β X).hom) : c = d := by
  have h : c.half.β = d.half.β := funext fun X => Iso.ext (e X)
  have h' : c.half = d.half := by
    generalize c.half = u, d.half = v at h ⊢
    cases u
    cases v
    congr
  cases c
  cases d
  congr

/-- Forget the central structure on a commutative algebra object in `Z(C)`,
retaining its given half-braiding as a central structure on the image algebra. -/
@[instance_reducible] def ofCenter (L : Mon (Center C)) [IsCommMonObj L.X] :
    CentralMonObj ((Center.forget C).mapMon.obj L).X where
  half := L.X.2
  one X := by
    change (𝟙 _ ≫ η[L.X].f) ▷ X ≫ (L.X.2.β X).hom = _ ≫ X ◁ (𝟙 _ ≫ η[L.X].f)
    rw [Category.id_comp]
    exact η[L.X].comm X
  mul X := by
    change (𝟙 _ ≫ μ[L.X].f) ▷ X ≫ (L.X.2.β X).hom = _ ≫ X ◁ (𝟙 _ ≫ μ[L.X].f)
    rw [Category.id_comp]
    exact μ[L.X].comm X
  comm := by
    change _ ≫ (𝟙 _ ≫ μ[L.X].f) = 𝟙 _ ≫ μ[L.X].f
    rw [Category.id_comp]
    exact congrArg Center.Hom.f (IsCommMonObj.mul_comm L.X)

variable {A X : C} [MonObj A] [CentralMonObj A]

/-- The prescribed half-braiding of the algebra, with `A` as an explicit parameter. -/
abbrev crossing (A : C) [MonObj A] [CentralMonObj A] := half (A := A)

/-- Move `A` across a right module and then act on the right. -/
def leftAction (r : RightModuleObject A X) : A ⊗ X ⟶ X :=
  ((crossing A).β X).hom ≫ r.act

variable (r : RightModuleObject A X)

@[reassoc] theorem leftAction_unit :
    η[A] ▷ X ≫ leftAction r = (λ_ X).hom := by
  rw [leftAction, one_assoc, r.unit, Iso.inv_hom_id, Category.comp_id]

@[reassoc] theorem leftAction_middle :
    leftAction r ▷ A ≫ r.act = (α_ A X A).hom ≫ A ◁ r.act ≫ leftAction r := by
  simp only [leftAction, comp_whiskerRight, Category.assoc, HalfBraiding.naturality_assoc,
    HalfBraiding.monoidal, Iso.hom_inv_id_assoc]
  rw [← r.assoc, ← whiskerLeft_comp_assoc, comm, r.assoc, Iso.hom_inv_id_assoc]

@[reassoc] theorem leftAction_assoc :
    μ[A] ▷ X ≫ leftAction r = (α_ A A X).hom ≫ A ◁ leftAction r ≫ leftAction r := by
  change μ[A] ▷ X ≫ ((crossing A).β X).hom ≫ _ =
    (α_ A A X).hom ≫ A ◁ (((crossing A).β X).hom ≫ r.act) ≫ leftAction r
  rw [CentralMonObj.mul_assoc (A := A), whiskerLeft_comp]
  simp only [Category.assoc, r.assoc, Iso.hom_inv_id_assoc]
  have mid := congrArg ((α_ A X A).inv ≫ ·) (leftAction_middle r)
  simpa only [leftAction, comp_whiskerRight, Category.assoc, Iso.inv_hom_id_assoc] using
    (congrArg (fun f => (α_ A A X).hom ≫ A ◁ ((crossing A).β X).hom ≫ f) mid)

variable (R : Mon C) [CentralMonObj R.X]

/-- A central algebra makes every right module a bimodule. -/
def bimodule (M : RightModules R.X) : Bimod R R where
  X := M.A
  actLeft := leftAction M.action
  one_actLeft := leftAction_unit M.action
  left_assoc := leftAction_assoc M.action
  actRight := M.a
  actRight_one := M.action.unit
  right_assoc := M.action.assoc
  middle_assoc := leftAction_middle M.action

/-- A right-linear map automatically preserves the induced left actions. -/
def toBimod : RightModules R.X ⥤ Bimod R R where
  obj := bimodule R
  map f := {
    hom := f.f
    left_act_hom := by
      change (((crossing R.X).β _).hom ≫ _) ≫ f.f = _ ◁ f.f ≫ ((crossing R.X).β _).hom ≫ _
      rw [Category.assoc, HalfBraiding.naturality_assoc]
      exact ((crossing R.X).β _).hom ≫= (RightModules.hom_comm R.X f).symm
    right_act_hom := (RightModules.hom_comm R.X f).symm }

/-- Forgetting the extra proof of left linearity is inverse on Hom sets. -/
def toBimodFullyFaithful : (toBimod R).FullyFaithful where
  preimage f := { f := f.hom, h := f.right_act_hom.symm }

end CentralMonObj
end CatLib
