/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-25 12:49:56 +08:00
-/
module

public import CatLib.CategoryTheory.Linear.ModuleObjects.Diagonal.Restriction


/-! # Associativity of external tensor products
-/

@[expose] public section
noncomputable section
namespace CatLib.ModuleObjects.Diagonal
open CategoryTheory Category Limits MonoidalCategory
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000

universe u v w
open scoped TensorProduct
variable {k : Type*} [CommRing k]
  {C : Type*} [Category* C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C]
  {A B : Type*} [Ring A] [Ring B] [Algebra k A] [Algebra k B]

variable {L : Type*} [Ring L] [Algebra k L]
  (X : ModuleObjects k A C) (Y : ModuleObjects k B C) (Z : ModuleObjects k L C)

theorem external_assoc (p : A ⊗[k] B ⊗[k] L) :
    ((external (external X Y) Z).ρ p).asHom ≫ (α_ X.obj Y.obj Z.obj).hom =
      (α_ X.obj Y.obj Z.obj).hom ≫
        ((external X (external Y Z)).ρ (TensorProduct.assoc k A B L p)).asHom := by
  induction p using TensorProduct.inductionOn with
  | tmul x c =>
    induction x using TensorProduct.inductionOn with
    | tmul a b =>
      rw [TensorProduct.assoc_tmul, external_tmul, external_tmul, external_tmul, external_tmul,
        associator_naturality]
    | add p q hp hq =>
      rw [TensorProduct.add_tmul, map_add, map_add, map_add, End.add_asHom, End.add_asHom,
        Preadditive.add_comp, Preadditive.comp_add, hp, hq]
  | add p q hp hq =>
    rw [map_add, map_add, map_add, End.add_asHom, End.add_asHom,
      Preadditive.add_comp, Preadditive.comp_add, hp, hq]

variable (k C)

/-- The canonical action of the ground ring on the unit. -/
def base : ModuleObjects k k C :=
  ⟨𝟙_ C, Algebra.ofId k _⟩

variable {k C}

theorem external_lid (a : A) :
    ((external (base k C) X).ρ (1 ⊗ₜ[k] a)).asHom ≫ (λ_ X.obj).hom =
      (λ_ X.obj).hom ≫ (X.ρ a).asHom := by
  rw [external_tmul, map_one]
  change (𝟙 (𝟙_ C) ⊗ₘ (X.ρ a).asHom) ≫ _ = _
  rw [id_tensorHom, leftUnitor_naturality]

theorem external_rid (a : A) :
    ((external X (base k C)).ρ (a ⊗ₜ[k] 1)).asHom ≫ (ρ_ X.obj).hom =
      (ρ_ X.obj).hom ≫ (X.ρ a).asHom := by
  rw [external_tmul, map_one]
  change ((X.ρ a).asHom ⊗ₘ 𝟙 (𝟙_ C)) ≫ _ = _
  rw [tensorHom_id, rightUnitor_naturality]

end CatLib.ModuleObjects.Diagonal
