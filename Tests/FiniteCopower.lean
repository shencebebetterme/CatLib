/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-11 13:46:31 +08:00
-/
import CatLib.CategoryTheory.Linear.CopowerTensor

/-! Standalone checks for `Hom(V ⊙ X,Y) ≃ₗ[k] Homₖ(V,Hom(X,Y))` and its tensor law. -/

open CategoryTheory MonoidalCategory Limits CatLib FiniteCopower
open scoped TensorProduct

noncomputable section
variable (k : Type*) [Field k] {C : Type*} [Category* C] [Preadditive C] [Linear k C]
  [HasFiniteBiproducts C] (V W : Type*) [AddCommGroup V] [Module k V] [Module.Finite k V]
  [AddCommGroup W] [Module k W] [Module.Finite k W] (X Y : C)

example (l : V →ₗ[k] (X ⟶ Y)) (v : V) :
    ι k V X v ≫ (homEquiv k V X Y).symm l = l v := ι_desc k l v

variable [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C]

example (v : V) (w : W) :
    (ι k V X v ⊗ₘ ι k W Y w) ≫ (tensorIso k V W X Y (Iso.refl _)).hom =
      ι k (V ⊗[k] W) (X ⊗ Y) (v ⊗ₜ[k] w) := by
  exact (ι_pairMap k V W X Y (Iso.refl _) v w).trans (Category.id_comp _)

#print axioms CatLib.FiniteCopower.homEquiv
#print axioms CatLib.FiniteCopower.mapIso
#print axioms CatLib.FiniteCopower.map_tensor_ext
#print axioms CatLib.FiniteCopower.tensorIso
#print axioms CatLib.FiniteCopower.unitCrossing
