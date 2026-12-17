/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-11 21:01:41 +08:00
-/
import CatLib.TensorCategory.IntegralComparison

open CategoryTheory MonoidalCategory Opposite CatLib
open scoped TensorProduct

universe u w

variable (k : Type w) [Field k] {C : Type u} [Category.{w} C] [Abelian C] [Linear k C]
    [MonoidalCategory C] [MonoidalPreadditive C] [MultiringCategory k C] (P : C)
    (hF : IsFiberFunctorBase k ((linearCoyoneda k C).obj (op P))) (ξ : P ⟶ P ⊗ P)
    (d : SimpleClass C → ℕ)
    (b : ∀ i : SimpleClass C, Module.Basis (Fin (d i)) k (P ⟶ i.rep))
    (c : ∀ i j : SimpleClass C, Module.Basis (Fin (d i) × Fin (d j)) k (P ⟶ i.rep ⊗ j.rep))
    (h : ∀ i j m n, ξ ≫ (b i m ⊗ₘ b j n) = c i j (m, n))

example {X Y : C} (f : P ⟶ X) (g : P ⟶ Y) :
    ((integralTensorIso k P hF ξ d b c h).hom.app (X, Y)).hom (f ⊗ₜ[k] g) =
      ξ ≫ (f ⊗ₘ g) :=
  integralTensorIso_apply k P hF ξ d b c h f g

#print axioms CatLib.isIso_app_of_simple
#print axioms CatLib.IsFiberFunctorBase.isIso_tensorComparison
#print axioms CatLib.integralTensorIso
#print axioms CatLib.integralTensorIso_apply
