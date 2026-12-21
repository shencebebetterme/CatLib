/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-22 07:44:07 +08:00
-/
module

public import CatLib.TensorCategory.SchemeAction.Operators
public import CatLib.TensorCategory.ExactSequence.Centrality.Scheme.Tensor

/-! # The multiplication of the monad intertwines the diagonal action -/
@[expose] public section
noncomputable section
namespace CatLib
open CategoryTheory Limits MonoidalCategory Category
attribute [local instance] Abelian.hasFiniteBiproducts
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 600000
universe u
namespace SchemeAction
open Bimonad.Induced Functor.OplaxMonoidal
variable {k : Type u} [Field k] {D : Type*} [Category* D] [TensorCategory k D]
  (T : Monad D) [IsBimonad T]
local notation "K" => T.obj (𝟙_ D)
local notation "U" => 𝟙_ D
local notation "F" => T.toFunctor

def splitAt (w : T.obj (T.obj (𝟙_ D)) ⟶ 𝟙_ D) (X : D) : T.obj (T.obj X) ⟶ T.obj X :=
  T.map (l (F) X) ≫ δ (F) (K) (T.obj X) ≫ (w ⊗ₘ T.μ.app X) ≫ (λ_ _).hom

theorem split_mul (f : T.obj (𝟙_ D) ⟶ 𝟙_ D) (X : D) :
    T.μ.app X ≫ left (F) f X = splitAt T (T.μ.app (𝟙_ D) ≫ f) X := by
  rw [left,l,assoc,← T.μ.naturality_assoc,IsBimonad.mul_tensor_assoc,
    splitAt,l,T.map_comp,assoc,← tensorHom_id f, tensorHom_comp_tensorHom_assoc,comp_id]
  rfl

theorem split_eval (p f : T.obj (𝟙_ D) ⟶ 𝟙_ D) (X : D) :
    splitAt T (T.map p ≫ f) X =
      left (F) f (T.obj X) ≫ T.map (left (F) p X) ≫ T.μ.app X := by
  rw [← natural_assoc (F) f,splitAt,MonoidalCategory.tensorHom_def,comp_whiskerRight,
    assoc,assoc,δ_natural_left_assoc,← T.map_comp_assoc,leftUnitor_naturality,left,left]
  conv_rhs => rhs; lhs; rw [l]
  simp only [assoc,← T.map_comp_assoc,Iso.hom_inv_id,comp_id]

open MonoidalPreadditive
variable [T.toFunctor.Additive]

theorem mul_resolution {n : ℕ} (v : Fin n → (𝟙_ D ⟶ T.obj (𝟙_ D)))
    (p : Fin n → (T.obj (𝟙_ D) ⟶ 𝟙_ D)) (s : (∑ j, p j ≫ v j) = 𝟙 _)
    (f : T.obj (𝟙_ D) ⟶ 𝟙_ D) (X : D) :
    T.μ.app X ≫ left (F) f X =
    ∑ j, left (F) (T.map (v j) ≫ T.μ.app (𝟙_ D) ≫ f) (T.obj X) ≫
      T.map (left (F) (p j) X) ≫ T.μ.app X := by
  have e : T.μ.app (𝟙_ D) ≫ f = ∑ j, T.map (p j) ≫ T.map (v j) ≫ T.μ.app (𝟙_ D) ≫ f := by
    simp only [← T.map_comp_assoc,← Preadditive.sum_comp,← T.map_sum,s,T.map_id,id_comp]
  conv_lhs => rw [split_mul,e]
  simp only [← split_eval,splitAt,MonoidalCategory.tensorHom_def,sum_whiskerRight,
    Preadditive.sum_comp,Preadditive.comp_sum]

end SchemeAction
end CatLib