/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-22 04:22:53 +08:00
-/
module

public import CatLib.CategoryTheory.Linear.MonoidalTensorProduct
public import CatLib.TensorCategory.Unitary.Basic

/-! # Conjugate-linear daggers on linear tensor products -/
@[expose] public section
noncomputable section
namespace CatLib
open CategoryTheory MonoidalCategory
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

class DaggerLinear (C : Type*) [Category* C] [Preadditive C] [Linear ℂ C] [DaggerCategory C] :
    Prop where
  add {X Y : C} (f g : X ⟶ Y) : dagger (f + g) = dagger f + dagger g
  smul {X Y : C} (z : ℂ) (f : X ⟶ Y) : dagger (z • f) = star z • dagger f

instance (priority := low) {C : Type*} [Category* C] [Preadditive C] [Linear ℂ C]
    [CStarCategory C] : DaggerLinear C :=
  ⟨CStarCategory.dagger_add,CStarCategory.dagger_smul⟩

variable {C : Type*} [Category* C] [Preadditive C] [Linear ℂ C] [DaggerCategory C]
  [DaggerLinear C]

def daggerMap (X Y : C) : (X ⟶ Y) →ₗ⋆[ℂ] (Y ⟶ X) where
  toFun := dagger
  map_add' := DaggerLinear.add
  map_smul' := DaggerLinear.smul

namespace LinearTensorProduct
variable {D : Type*} [Category* D] [Preadditive D] [Linear ℂ D] [DaggerCategory D]
  [DaggerLinear D]
local notation "L" => LinearTensorProduct ℂ C D

def adj (X Y : L) : (X ⟶ Y) →ₗ⋆[ℂ] (Y ⟶ X) :=
  TensorProduct.map (daggerMap X.left Y.left) (daggerMap X.right Y.right)

@[simp] theorem adj_pure {X Y : L} (a : X.left ⟶ Y.left) (b : X.right ⟶ Y.right) :
    adj X Y (pure a b) = pure (dagger a) (dagger b) := rfl

instance pairDagger : DaggerCategory L where
  dagger := adj _ _
  dagger_id X := by rw [id_eq_pure,adj_pure]; simp
  dagger_comp f g := by
    induction f using hom_induction with
    | add a b ha hb => simp [Preadditive.add_comp,ha,hb]
    | tmul a b =>
      induction g using hom_induction with
      | add c d hc hd => simp [Preadditive.comp_add,hc,hd]
      | tmul c d => simp
  dagger_dagger f := by
    induction f using hom_induction with
    | add a b ha hb => simp [ha,hb]
    | tmul a b => simp

instance pairLinear : DaggerLinear L where
  add := map_add (adj _ _)
  smul := map_smulₛₗ (adj _ _)

theorem pure_unitary {X Y : L} {a : X.left ≅ Y.left} {b : X.right ≅ Y.right}
    (h : IsUnitaryIso a) (t : IsUnitaryIso b) : IsUnitaryIso (pureIso (X := X) (Y := Y) a b) := by
  change adj X Y (pure a.hom b.hom) = pure a.inv b.inv
  rw [adj_pure,h,t]

variable [MonoidalCategory C] [MonoidalCategory D] [MonoidalPreadditive C] [MonoidalPreadditive D]
  [MonoidalLinear ℂ C] [MonoidalLinear ℂ D]
  [UnitaryMonoidalCategory C] [UnitaryMonoidalCategory D]

instance pairUnitary : UnitaryMonoidalCategory L where
  tensor_dagger f g := by
    change adj _ _ (f ⊗ₘ g) = adj _ _ f ⊗ₘ adj _ _ g
    induction f using hom_induction with
    | add a b ha hb => simp only [MonoidalPreadditive.add_tensor,map_add,ha,hb]
    | tmul a b =>
      induction g using hom_induction with
      | add c d hc hd => simp only [MonoidalPreadditive.tensor_add,map_add,hc,hd]
      | tmul c d => simp [UnitaryMonoidalCategory.tensor_dagger]
  associator_unitary X Y Z := pure_unitary (UnitaryMonoidalCategory.associator_unitary
    X.left Y.left Z.left) (UnitaryMonoidalCategory.associator_unitary X.right Y.right Z.right)
  leftUnitor_unitary X := pure_unitary (UnitaryMonoidalCategory.leftUnitor_unitary X.left)
    (UnitaryMonoidalCategory.leftUnitor_unitary X.right)
  rightUnitor_unitary X := pure_unitary (UnitaryMonoidalCategory.rightUnitor_unitary X.left)
    (UnitaryMonoidalCategory.rightUnitor_unitary X.right)

end LinearTensorProduct
end CatLib
