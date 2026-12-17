/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-12 00:14:23 +08:00
-/
import CatLib.TensorCategory.Module.BlockMoritaProduct

open CategoryTheory MonoidalCategory CatLib CatLib.BlockMorita

noncomputable section
variable (k : Type*) [Field k] {C : Type*} [Category* C] [FiniteMultitensorCategory k C]
    {U : C} (u : Retract U (𝟙_ C))
local notation "B" => Block u u

example : letI := diagonalMonoidal k u; (𝟙_ B).obj = U := rfl
example (X Y : B) : letI := diagonalMonoidal k u; (X ⊗ Y).obj = X.obj ⊗ Y.obj := rfl
example (X Y Z : B) : letI := diagonalMonoidal k u
    (α_ X Y Z).hom.hom = (α_ X.obj Y.obj Z.obj).hom := rfl
example (X : B) : letI := diagonalMonoidal k u
    (λ_ X).hom.hom = u.i ▷ X.obj ≫ (λ_ X.obj).hom := rfl
example (X : B) : letI := diagonalMonoidal k u
    (ρ_ X).hom.hom = X.obj ◁ u.i ≫ (ρ_ X.obj).hom := rfl

#print axioms tensor_mem_block
#print axioms blockTensor
#print axioms diagonalMonoidal
#print axioms diagonalMonoidalPreadditive
#print axioms diagonalMonoidalLinear
