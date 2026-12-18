/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-18 22:21:29 +08:00
-/
module

public import CatLib.FusionCategory.DeligneProduct
public import CatLib.CategoryTheory.Linear.MatrixFunctor
public import CatLib.TensorCategory.Equivariantization.CategoricalDimension

/-! # Strict exchange of two Deligne factors

On the finite-family model the factor exchange leaves the family index
unchanged and transposes the tensor product of Hom spaces. In particular
its square is the identity even on morphisms, without a braiding on C.
-/

@[expose] public section
noncomputable section
namespace CatLib.Frobenius.DeligneExchange
open CategoryTheory MonoidalCategory LinearTensorProduct DeligneTensorProduct AdditiveEnvelope
open scoped TensorProduct Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000
variable (k : Type*) [Field k] (C : Type*) [Category* C] [Preadditive C] [Linear k C]
local notation "L" => LinearTensorProduct k C C

def transpose : L ⥤ L where
  obj X := ⟨X.right, X.left⟩
  map {X Y} f := TensorProduct.comm k (X.left ⟶ Y.left) (X.right ⟶ Y.right) f
  map_id _ := rfl
  map_comp {X Y Z} f g := by
    change (TensorProduct.comm k _ _) (composition X Y Z f g) =
      composition (⟨X.right,X.left⟩ : L) (⟨Y.right,Y.left⟩ : L) (⟨Z.right,Z.left⟩ : L)
        (TensorProduct.comm k _ _ f) (TensorProduct.comm k _ _ g)
    induction f using TensorProduct.inductionOn with
    | add _ _ h t => simp [h,t]
    | tmul a b =>
      induction g using TensorProduct.inductionOn with
      | add _ _ h t => simp only [map_add,h,t]
      | tmul _ _ => rfl

instance : (transpose k C).Additive where
  map_add {X Y} {f g} := (TensorProduct.comm k (X.left ⟶ Y.left) (X.right ⟶ Y.right)).map_add f g

instance : (transpose k C).Linear k where
  map_smul {X Y} f r := (TensorProduct.comm k (X.left ⟶ Y.left) (X.right ⟶ Y.right)).map_smul r f

variable [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C]

private theorem trans_tensor {X Y Z W : L} (f : X ⟶ Y) (g : Z ⟶ W) :
    (transpose k C).map (f ⊗ₘ g) = (transpose k C).map f ⊗ₘ (transpose k C).map g := by
  induction f using hom_induction with
  | add _ _ h t => simp [MonoidalPreadditive.add_tensor,h,t]
  | tmul a b =>
    induction g using hom_induction with
    | add _ _ h t => simp [MonoidalPreadditive.tensor_add,h,t]
    | tmul _ _ => rfl

instance : (transpose k C).Monoidal := Functor.CoreMonoidal.toMonoidal {
  εIso := Iso.refl _
  μIso := fun _ _ => Iso.refl _
  μIso_hom_natural_left := fun f X => by
    simp only [Iso.refl_hom, Category.id_comp, Category.comp_id, ← tensorHom_id, trans_tensor]
    rfl
  μIso_hom_natural_right := fun X f => by
    simp only [Iso.refl_hom, Category.id_comp, Category.comp_id, ← id_tensorHom, trans_tensor]
    rfl
  associativity := fun X Y Z => by simp; rfl
  left_unitality := fun X => by simp; rfl
  right_unitality := fun X => by simp; rfl }

local notation "Q" => Mat_ (LinearTensorProduct k C C)
abbrev swap : Q ⥤ Q := (transpose k C).mapMat_

omit [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C] in
theorem swap_twice {X Y : Q} (f : X ⟶ Y) :
    (swap k C).map ((swap k C).map f) = f := by
  funext i j
  exact (TensorProduct.comm k ((X.X i).left ⟶ (Y.X j).left)
    ((X.X i).right ⟶ (Y.X j).right)).symm_apply_apply (f i j)

theorem swap_unit : Functor.LaxMonoidal.ε (swap k C) = 𝟙 _ :=
  (id_eq_reindex _).symm

theorem swap_tensor (X Y : Q) : Functor.LaxMonoidal.μ (swap k C) X Y = 𝟙 _ :=
  (id_eq_reindex _).symm

end CatLib.Frobenius.DeligneExchange
