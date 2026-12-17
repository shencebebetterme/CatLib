/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-11 00:16:07 +08:00
-/
module

public import CatLib.CategoryTheory.Linear.BraidedTensorProduct

/-! # Monoidal lifts from pairs to the linear tensor product

A separately linear tensor functor `F : C × D ⥤ A` has a strong tensor extension to
the linear tensor product. The structural maps on pairs are unchanged. Naturality
on arbitrary morphisms follows by induction from pure tensors `f ⊗ₜ g`.
-/

@[expose] public section
noncomputable section
open CategoryTheory MonoidalCategory Functor.LaxMonoidal
open scoped Prod
namespace CatLib.LinearTensorProduct
set_option backward.isDefEq.respectTransparency false
attribute [local instance] productBraiding
variable {C D A : Type*} [Category* C] [Category* D] [Category* A]
    [Preadditive C] [Preadditive D] [Preadditive A] [MonoidalCategory C] [MonoidalCategory D]
    [MonoidalCategory A] [MonoidalPreadditive C] [MonoidalPreadditive D] [MonoidalPreadditive A]
    (R : Type*) [CommRing R] [Linear R C] [Linear R D] [Linear R A]
    [MonoidalLinear R C] [MonoidalLinear R D]
    (F : C × D ⥤ A)
    [∀ Y, (Prod.sectL C Y ⋙ F).Additive] [∀ Y, (Prod.sectL C Y ⋙ F).Linear R]
    [∀ X, (Prod.sectR X D ⋙ F).Additive] [∀ X, (Prod.sectR X D ⋙ F).Linear R]
local notation "L" => LinearTensorProduct R C D

omit [MonoidalCategory C] [MonoidalCategory D] [MonoidalCategory A]
  [MonoidalPreadditive C] [MonoidalPreadditive D] [MonoidalPreadditive A]
  [MonoidalLinear R C] [MonoidalLinear R D] in
theorem lift_pure {X Y : L} (f : X.left ⟶ Y.left) (g : X.right ⟶ Y.right) :
    (lift R F).map (pure (X := X) (Y := Y) f g) = F.map (f ×ₘ g) :=
  liftHom_tmul R F f g

instance [F.Monoidal] : (lift R F).Monoidal := Functor.CoreMonoidal.toMonoidal {
  εIso := Functor.Monoidal.εIso F
  μIso := fun X Y => Functor.Monoidal.μIso F (X.left,X.right) (Y.left,Y.right)
  μIso_hom_natural_left := fun {X Y} f Z => by
    induction f using hom_induction with
    | add f g hf hg =>
      simp only [Functor.map_add,MonoidalPreadditive.add_whiskerRight,Preadditive.add_comp,
        Preadditive.comp_add,hf,hg]
    | tmul a b =>
      rw [← tensorHom_id (pure a b), id_eq_pure Z, pure_tensor, lift_pure, lift_pure]
      simp only [tensorHom_id]
      exact μ_natural_left (F := F) (a ×ₘ b) (Z.left,Z.right)
  μIso_hom_natural_right := fun {X Y} Z f => by
    induction f using hom_induction with
    | add f g hf hg =>
      simp only [Functor.map_add,MonoidalPreadditive.whiskerLeft_add,Preadditive.add_comp,
        Preadditive.comp_add,hf,hg]
    | tmul a b =>
      rw [← id_tensorHom Z (pure a b), id_eq_pure Z, pure_tensor, lift_pure, lift_pure]
      simp only [id_tensorHom]
      exact μ_natural_right (F := F) (Z.left,Z.right) (a ×ₘ b)
  associativity := fun X Y Z => by
    have h : (α_ X Y Z).hom = pure (α_ X.left Y.left Z.left).hom (α_ X.right Y.right Z.right).hom := rfl
    rw [h, lift_pure]
    exact associativity F (X.left,X.right) (Y.left,Y.right) (Z.left,Z.right)
  left_unitality := fun X => by
    have h : (λ_ X).hom = pure (λ_ X.left).hom (λ_ X.right).hom := rfl
    rw [h, lift_pure]
    exact left_unitality F (X.left,X.right)
  right_unitality := fun X => by
    have h : (ρ_ X).hom = pure (ρ_ X.left).hom (ρ_ X.right).hom := rfl
    rw [h, lift_pure]
    exact right_unitality F (X.left,X.right) }

instance [BraidedCategory C] [BraidedCategory D] [BraidedCategory A] [F.Braided] :
    (lift R F).Braided where
  braided X Y := by
    have h : (β_ X Y).hom = pure (β_ X.left Y.left).hom (β_ X.right Y.right).hom := rfl
    rw [h,lift_pure]
    exact Functor.LaxBraided.braided (F := F) (X.left,X.right) (Y.left,Y.right)

end CatLib.LinearTensorProduct
