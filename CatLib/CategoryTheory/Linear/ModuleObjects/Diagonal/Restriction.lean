/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-25 12:49:28 +08:00
-/
module

public import CatLib.CategoryTheory.Linear.ModuleObjects.Diagonal.External


/-! # Restriction of the two coefficient actions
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

variable {A' B' : Type*} [Ring A'] [Ring B'] [Algebra k A'] [Algebra k B']

section
variable (C)

/-- Restriction along a map of algebras leaves the carrier unchanged. -/
def restrict (f : A' →ₐ[k] A) : ModuleObjects k A C ⥤ ModuleObjects k A' C where
  obj X := ⟨X.obj, X.ρ.comp f⟩
  map g := ⟨g.val, fun a => comm g (f a)⟩

variable (f : A' →ₐ[k] A)

instance : (restrict C f).Faithful where
  map_injective e := by have h := congrArg hom e; exact ext h

instance : (restrict C f).Additive where map_add := rfl
instance : (restrict C f).Linear k where map_smul _ _ := rfl
end

variable (X : ModuleObjects k A C) (Y : ModuleObjects k B C)

theorem external_restrict (f : A' →ₐ[k] A) (g : B' →ₐ[k] B) (p : A' ⊗[k] B') :
    ((external ((restrict C f).obj X) ((restrict C g).obj Y)).ρ p).asHom =
    ((external X Y).ρ (TensorProduct.map f.toLinearMap g.toLinearMap p)).asHom := by
  induction p using TensorProduct.inductionOn with
  | tmul a b => rw [TensorProduct.map_tmul, external_tmul, external_tmul]; rfl
  | add p q hp hq => rw [map_add, map_add, map_add, End.add_asHom, End.add_asHom, hp, hq]

theorem external_left (f : A' →ₐ[k] A) (p : A' ⊗[k] B) :
    ((external ((restrict C f).obj X) Y).ρ p).asHom =
    ((external X Y).ρ (f.toLinearMap.rTensor B p)).asHom :=
  external_restrict X Y f (AlgHom.id k B) p

theorem external_right (g : B' →ₐ[k] B) (p : A ⊗[k] B') :
    ((external X ((restrict C g).obj Y)).ρ p).asHom =
    ((external X Y).ρ (g.toLinearMap.lTensor A p)).asHom :=
  external_restrict X Y (AlgHom.id k A) g p

end CatLib.ModuleObjects.Diagonal
