/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-25 14:03:07 +08:00
-/
module

public import CatLib.CategoryTheory.Linear.ModuleObjects.Diagonal.Bar.Change.Associativity


/-! # Twisting a coproduct leaves the ordinary module category unchanged

The identity on modules becomes a tensor equivalence with the inverse
twist as comparison. The construction works for module objects in any
linear monoidal category.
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

/-- A copy of the twisted bialgebra indexed by the proof of coassociativity,
so that original and twisted tensor products can coexist. -/
def Form (_ : TwistEquation k x) := Twisted x

instance : Ring (Form x h) := inferInstanceAs (Ring (Twisted x))
instance : Algebra k (Form x h) := inferInstanceAs (Algebra k (Twisted x))
instance : Bialgebra k (Form x h) := twistedBialgebra x h

variable (C)

/-- Identity on the underlying module category. -/
def transfer : ModuleObjects k H C ⥤ ModuleObjects k (Form x h) C :=
  𝟭 (ModuleObjects k H C)

instance : (transfer C x h).IsEquivalence :=
  inferInstanceAs (𝟭 (ModuleObjects k H C)).IsEquivalence

instance : (transfer C x h).Additive := inferInstanceAs (𝟭 (ModuleObjects k H C)).Additive

instance : (transfer C x h).Linear k :=
  inferInstanceAs ((𝟭 (ModuleObjects k H C)).Linear k)

variable {C} (X Y : ModuleObjects k H C)

def inverseAction : (external X Y).obj ≅ (external X Y).obj where
  hom := ((external X Y).ρ x.inv).asHom
  inv := ((external X Y).ρ x.val).asHom
  hom_inv_id := by rw [← End.mul_asHom, ← map_mul, x.val_inv, map_one]; rfl
  inv_hom_id := by rw [← End.mul_asHom, ← map_mul, x.inv_val, map_one]; rfl

theorem intertwines (a : H) :
    ((external X Y).ρ (twistedDelta x a)).asHom ≫ (inverseAction x X Y).hom =
      (inverseAction x X Y).hom ≫ ((external X Y).ρ (Δ a)).asHom := by
  change _ ≫ ((external X Y).ρ x.inv).asHom = ((external X Y).ρ x.inv).asHom ≫ _
  rw [← End.mul_asHom, ← End.mul_asHom, ← map_mul, ← map_mul, twistedDelta_apply,
    ← mul_assoc, ← mul_assoc, x.inv_val, one_mul]
  rfl

def tensorIso :
    (transfer C x h).obj X ⊗ (transfer C x h).obj Y ≅ (transfer C x h).obj (X ⊗ Y) :=
  isoOfUnderlying (inverseAction x X Y) (intertwines x X Y)

variable (C) in
def unitIso : 𝟙_ _ ≅ (transfer C x h).obj (𝟙_ _) := Iso.refl _

end CatLib.ModuleObjects.Diagonal.Bar.Change
