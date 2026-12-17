/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-14 15:37:23 +08:00
-/
module

public import CatLib.CategoryTheory.Linear.MonoidalTensorProduct

/-! # Exchanging the two factors of a linear tensor square

The two parities of §9.3 act strictly on pure pairs. These identities give
the associator before cutting down the unit and adjoining direct sums.
-/

@[expose] public section
noncomputable section
namespace CatLib.Frobenius.Exchange
open CategoryTheory MonoidalCategory LinearTensorProduct
open scoped TensorProduct
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000

variable {k A : Type*} [CommRing k] [Category* A] [Preadditive A] [Linear k A]
local notation "L" => LinearTensorProduct k A A

abbrev swap : L ⥤ L where
  obj X := ⟨X.right,X.left⟩
  map f := (TensorProduct.comm k _ _) f
  map_id _ := rfl
  map_comp f g := by
    induction f using hom_induction with
    | tmul a b =>
      induction g using hom_induction with
      | tmul c d => rfl
      | add _ _ h i => rw [Preadditive.comp_add, map_add, h, i, map_add, Preadditive.comp_add]
    | add _ _ h i => rw [Preadditive.add_comp, map_add, h, i, map_add, Preadditive.add_comp]

instance : (swap (k := k) (A := A)).Additive where
  map_add := (TensorProduct.comm k _ _).map_add _ _

instance : (swap (k := k) (A := A)).Linear k where
  map_smul f r := (TensorProduct.comm k _ _).map_smul r f

@[simp] theorem swap_swap {X Y : L} (f : X ⟶ Y) : swap.map (swap.map f) = f :=
  (TensorProduct.comm k _ _).symm_apply_apply f

variable [MonoidalCategory A] [MonoidalPreadditive A] [MonoidalLinear k A]

@[simp] theorem swap_tensor {X Y Z W : L} (f : X ⟶ Y) (g : Z ⟶ W) :
    swap.map (f ⊗ₘ g) = swap.map f ⊗ₘ swap.map g := by
  induction f using hom_induction with
  | tmul a b =>
    induction g using hom_induction with
    | tmul c d => rfl
    | add _ _ h i => rw [MonoidalPreadditive.tensor_add, Functor.map_add, h, i, Functor.map_add,
        MonoidalPreadditive.tensor_add]
  | add _ _ h i => rw [MonoidalPreadditive.add_tensor, Functor.map_add, h, i, Functor.map_add,
      MonoidalPreadditive.add_tensor]

abbrev act (g : Bool) : L ⥤ L := if g then swap else 𝟭 _

instance (g : Bool) : (act (k := k) (A := A) g).Additive := by
  cases g <;> simp only [act, Bool.false_eq_true, ↓reduceIte] <;> infer_instance
instance (g : Bool) : (act (k := k) (A := A) g).Linear k := by
  cases g <;> simp only [act, Bool.false_eq_true, ↓reduceIte] <;> infer_instance

def assoc (g h : Bool) (X Y Z : L) :
    (X ⊗ (act g).obj Y) ⊗ (act (g ^^ h)).obj Z ≅ X ⊗ (act g).obj (Y ⊗ (act h).obj Z) := by
  cases g <;> cases h <;> exact α_ _ _ _

theorem natural (g h : Bool) {X X' Y Y' Z Z' : L} (f : X ⟶ X') (a : Y ⟶ Y') (b : Z ⟶ Z') :
    ((f ⊗ₘ (act g).map a) ⊗ₘ (act (g ^^ h)).map b) ≫ (assoc g h X' Y' Z').hom =
    (assoc g h X Y Z).hom ≫ (f ⊗ₘ (act g).map (a ⊗ₘ (act h).map b)) := by
  cases g <;> cases h
  · exact associator_naturality f a b
  · exact associator_naturality f a (swap.map b)
  · exact (associator_naturality f (swap.map a) (swap.map b)).trans
      (congrArg (fun t => (α_ X (swap.obj Y) (swap.obj Z)).hom ≫ (f ⊗ₘ t))
        (swap_tensor a b).symm)
  · have e : swap.map (a ⊗ₘ swap.map b) = swap.map a ⊗ₘ b := by
      rw [swap_tensor,swap_swap]
    exact (associator_naturality f (swap.map a) b).trans
      (congrArg (fun t => (α_ X (swap.obj Y) Z).hom ≫ (f ⊗ₘ t)) e.symm)

end CatLib.Frobenius.Exchange
