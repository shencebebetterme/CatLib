/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-10 00:06:41 +08:00
-/
module

public import CatLib.TensorCategory.Module.AlgebraTensor

/-! # Right modules over a commutative algebra in a braided category

Crossing the algebra strand in front of a right module supplies its left action.
Locality means that crossing behind gives the same left action (DMNO, §3.5).
-/

@[expose] public section
noncomputable section
namespace CatLib
open CategoryTheory MonoidalCategory BraidedCategory MonObj Limits
set_option backward.isDefEq.respectTransparency false

variable {C : Type*} [Category* C] [MonoidalCategory C] [BraidedCategory C]

namespace RightModuleObject
variable {A X : C} [MonObj A] (r : RightModuleObject A X)

/-- The braiding turns a right action into the map `λ = ρ ∘ c_{A,X}`. -/
def braidedLeftAction : A ⊗ X ⟶ X := (β_ A X).hom ≫ r.act

@[reassoc] theorem braidedLeftAction_unit :
    η[A] ▷ X ≫ r.braidedLeftAction = (λ_ X).hom := by
  simp [braidedLeftAction, braiding_tensorUnit_left, r.unit]

variable [IsCommMonObj A]

/-- Commutativity `μ ∘ c_{A,A} = μ` makes the two actions commute on `A ⊗ X ⊗ A`. -/
@[reassoc] theorem braidedLeftAction_middle :
    r.braidedLeftAction ▷ A ≫ r.act =
      (α_ A X A).hom ≫ A ◁ r.act ≫ r.braidedLeftAction := by
  simp only [braidedLeftAction, comp_whiskerRight, Category.assoc,
    braiding_naturality_right_assoc, braiding_tensor_right_hom, Iso.hom_inv_id_assoc]
  rw [← r.assoc, ← whiskerLeft_comp_assoc, IsCommMonObj.mul_comm, r.assoc, Iso.hom_inv_id_assoc]

/-- Associativity of the induced left action, `λ ∘ (μ ⊗ id) = λ ∘ (id ⊗ λ) ∘ α`. -/
@[reassoc] theorem braidedLeftAction_assoc :
    μ[A] ▷ X ≫ r.braidedLeftAction =
      (α_ A A X).hom ≫ A ◁ r.braidedLeftAction ≫ r.braidedLeftAction := by
  change μ[A] ▷ X ≫ (β_ A X).hom ≫ _ =
    (α_ A A X).hom ≫ A ◁ ((β_ A X).hom ≫ r.act) ≫ r.braidedLeftAction
  rw [braiding_naturality_left_assoc, braiding_tensor_left_hom, whiskerLeft_comp]
  simp only [Category.assoc, r.assoc, Iso.hom_inv_id_assoc]
  have mid := (congrArg ((α_ A X A).inv ≫ ·) r.braidedLeftAction_middle)
  simpa only [braidedLeftAction, comp_whiskerRight, Category.assoc, Iso.inv_hom_id_assoc] using
    (congrArg (fun f => (α_ A A X).hom ≫ A ◁ (β_ A X).hom ≫ f) mid)

end RightModuleObject

namespace RightModules
variable (A : Mon C) [IsCommMonObj A.X]

/-- The bimodule associated to a right module has actions `(ρ ∘ c_{A,M}, ρ)`. -/
def braidedBimodule (M : RightModules A.X) : Bimod A A where
  X := M.A
  actLeft := M.action.braidedLeftAction
  one_actLeft := M.action.braidedLeftAction_unit
  left_assoc := M.action.braidedLeftAction_assoc
  actRight := M.a
  actRight_one := M.action.unit
  right_assoc := M.action.assoc
  middle_assoc := M.action.braidedLeftAction_middle

/-- Every right-linear map also intertwines the induced left actions. -/
def toBraidedBimod : RightModules A.X ⥤ Bimod A A where
  obj := braidedBimodule A
  map f := {
    hom := f.f
    left_act_hom := by
      change ((β_ _ _).hom ≫ _) ≫ f.f = _ ◁ f.f ≫ (β_ _ _).hom ≫ _
      rw [Category.assoc, braiding_naturality_right_assoc]
      exact (β_ _ _).hom ≫= (hom_comm A.X f).symm
    right_act_hom := (hom_comm A.X f).symm }

/-- Forgetting the left-linearity proof identifies both Hom sets. -/
def toBraidedBimodFullyFaithful : (toBraidedBimod A).FullyFaithful where
  preimage f := { f := f.hom, h := f.right_act_hom.symm }

end RightModules
end CatLib
