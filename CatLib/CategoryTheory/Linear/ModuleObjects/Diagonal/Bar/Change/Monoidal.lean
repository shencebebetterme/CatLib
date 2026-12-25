/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-25 14:04:47 +08:00
-/
module

public import CatLib.CategoryTheory.Linear.ModuleObjects.Diagonal.Bar.Change.Unit


/-! # The tensor equivalence induced by a twist
-/

@[expose] public section
noncomputable section
namespace CatLib.ModuleObjects.Diagonal.Bar.Change
open CategoryTheory Category Limits MonoidalCategory
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000

universe u v w
open scoped TensorProduct
variable {k H : Type u} [CommRing k] [Ring H] [Bialgebra k H]
open CatLib.TensorNerve Coalgebra
variable {C : Type*} [Category* C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C]
local notation "𝒱" => Ground k
local notation "U" => forget k H (Ground k)
open SimplexCategory Simplicial
variable {l m n : ℕ}
open CatLib.Cosimplicial
local notation "T₂" => H ⊗[k] H
local notation "T₃" => H ⊗[k] (H ⊗[k] H)
local notation "Δ" => Bialgebra.comulAlgHom k H
local notation "ε" => Bialgebra.counitAlgHom k H
variable (x : (H ⊗[k] H)ˣ) (h : TwistEquation k x)

variable (C)

/-- The module functor keeps each action, and compares products via x⁻¹. -/
def core : (transfer C x h).CoreMonoidal where
  εIso := scalarUnit C x h
  μIso := tensorIso x h
  μIso_hom_natural_left f Y := by
    apply ext
    rw [hom_comp, hom_comp, hom_right]
    have p := (external_comm f (𝟙 Y) x.inv).symm
    rw [hom_id, tensorHom_id] at p
    change _ = _ ≫ hom (f ▷ Y)
    rw [hom_right]
    exact p
  μIso_hom_natural_right X f := by
    apply ext
    rw [hom_comp, hom_comp, hom_left]
    have p := (external_comm (𝟙 X) f x.inv).symm
    rw [hom_id, id_tensorHom] at p
    change _ = _ ≫ hom (X ◁ f)
    rw [hom_left]
    exact p
  associativity X Y Z := by
    apply ext
    simp only [hom_comp, hom_left, hom_right]
    exact comparison_assoc X Y Z h
  left_unitality X := by
    apply ext
    simp only [hom_comp, hom_right]
    symm
    change ((weight x).val • 𝟙 (𝟙_ C)) ▷ X.obj ≫
      (inverseAction x (unit k H C) X).hom ≫ (λ_ X.obj).hom = _
    rw [MonoidalLinear.smul_whiskerRight, id_whiskerRight, ← left_scalar x h X]
    exact (inverseAction x (unit k H C) X).inv_hom_id_assoc _
  right_unitality X := by
    apply ext
    simp only [hom_comp, hom_left]
    symm
    change X.obj ◁ ((weight x).val • 𝟙 (𝟙_ C)) ≫
      (inverseAction x X (unit k H C)).hom ≫ (ρ_ X.obj).hom = _
    rw [MonoidalLinear.whiskerLeft_smul, whiskerLeft_id, ← right_scalar x h X]
    exact (inverseAction x X (unit k H C)).inv_hom_id_assoc _

instance : (transfer C x h).Monoidal := (core C x h).toMonoidal

variable {C} in
theorem transfer_μ (X Y : ModuleObjects k H C) :
    hom (CategoryTheory.Functor.LaxMonoidal.μ (transfer C x h) X Y) =
      ((external X Y).ρ x.inv).asHom := rfl

theorem transfer_ε :
    hom (CategoryTheory.Functor.LaxMonoidal.ε (transfer C x h)) =
      (weight x).val • 𝟙 (𝟙_ C) := rfl

end CatLib.ModuleObjects.Diagonal.Bar.Change
