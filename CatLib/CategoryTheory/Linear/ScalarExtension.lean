/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-12 16:18:20 +08:00
-/
module

public import CatLib.CategoryTheory.Linear.ScalarObject
public import Mathlib.RingTheory.Flat.FaithfullyFlat.Basic
public import Mathlib.LinearAlgebra.Basis.VectorSpace

/-! # Hom-wise scalar extension of a linear category

Tensoring with the one-object category of L gives the correct composition,
monoidal structure, duality and braiding. The resulting category is
L-linear and receives the faithful change-of-scalars functor.
-/

@[expose] public section
noncomputable section
namespace CatLib.ScalarExtension
open CategoryTheory MonoidalCategory LinearTensorProduct
open scoped TensorProduct
set_option backward.isDefEq.respectTransparency false

variable {K L C : Type*} [Field K] [CommRing L] [Algebra K L]
  [Category* C] [Preadditive C] [Linear K C]
local notation "D" => ScalarExtension K L C

local instance (X Y : D) : Module L (X ⟶ Y) :=
  inferInstanceAs (Module L (L ⊗[K] (X.right ⟶ Y.right)))

/-- The left tensor factor acts on Hom spaces. -/
@[instance_reducible] def linear : Linear L D where
  homModule X Y := inferInstanceAs (Module L (L ⊗[K] (X.right ⟶ Y.right)))
  smul_comp X Y Z r f g := by
    induction f using hom_induction with
    | add _ _ h i => rw [smul_add, Preadditive.add_comp,Preadditive.add_comp,smul_add,h,i]
    | tmul a b =>
      induction g using hom_induction with
      | add _ _ h i => rw [Preadditive.comp_add,Preadditive.comp_add,smul_add,h,i]
      | tmul c d =>
        change ((c * (r * a)) : L) ⊗ₜ[K] (b ≫ d) = (r * (c * a)) ⊗ₜ[K] (b ≫ d)
        rw [mul_left_comm]
  comp_smul X Y Z f r g := by
    induction f using hom_induction with
    | add _ _ h i => rw [Preadditive.add_comp,Preadditive.add_comp,smul_add,h,i]
    | tmul a b =>
      induction g using hom_induction with
      | add _ _ h i => rw [smul_add,Preadditive.comp_add,Preadditive.comp_add,smul_add,h,i]
      | tmul c d =>
        change ((r * c) * a : L) ⊗ₜ[K] (b ≫ d) = (r * (c * a)) ⊗ₜ[K] (b ≫ d)
        rw [mul_assoc]

attribute [local instance] linear

variable (K L C)

/-- Extend a map by tensoring it with 1. -/
def of : C ⥤ D where
  obj X := ⟨SingleObj.star L,X⟩
  map f := (1 : L) ⊗ₜ[K] f
  map_comp f g := by
    change (1 : L) ⊗ₜ[K] (f ≫ g) = (1 * 1 : L) ⊗ₜ[K] (f ≫ g)
    rw [one_mul]

instance : (of K L C).Additive where
  map_add := TensorProduct.tmul_add _ _ _

instance [Nontrivial L] : (of K L C).Faithful where
  map_injective {X Y} f g h := by
    apply sub_eq_zero.mp
    apply (Module.FaithfullyFlat.one_tmul_eq_zero_iff (A := L) (R := K) _ _).mp
    rw [TensorProduct.tmul_sub, sub_eq_zero]
    exact h

instance : (of K L C).EssSurj where
  mem_essImage X := ⟨X.right,⟨Iso.refl _⟩⟩

theorem of_smul {X Y : C} (a : K) (f : X ⟶ Y) :
    (of K L C).map (a • f) = algebraMap K L a • (of K L C).map f := by
  change (1 : L) ⊗ₜ[K] (a • f) = (algebraMap K L a * 1) ⊗ₜ[K] f
  rw [← TensorProduct.smul_tmul, Algebra.smul_def]

variable {K L C}

@[elab_as_elim] theorem map_induction {X Y : C}
    {P : ((of K L C).obj X ⟶ (of K L C).obj Y) → Prop} (f : _)
    (map : ∀ g, P ((of K L C).map g))
    (smul : ∀ (a : L) g, P g → P (a • g))
    (add : ∀ g h, P g → P h → P (g + h)) : P f := by
  induction f using hom_induction with
  | add _ _ h i => exact add _ _ h i
  | tmul a b =>
    have eq : pure (X := (of K L C).obj X) (Y := (of K L C).obj Y) a b =
        (a : L) • (of K L C).map b := by
      change a ⊗ₜ[K] b = (a * 1 : L) ⊗ₜ[K] b
      rw [mul_one]
    rw [eq]
    exact smul _ _ (map b)

end CatLib.ScalarExtension
