/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-18 13:04:19 +08:00
-/
module

public import CatLib.TensorCategory.ExactSequence.Centrality.Flip

/-! # The regular orbit of the kernel fiber functor -/

@[expose] public section
noncomputable section
namespace CatLib
open CategoryTheory Limits MonoidalCategory Category
attribute [local instance] Abelian.hasFiniteBiproducts
set_option backward.isDefEq.respectTransparency false

open UnitHom.Small Functor.LaxMonoidal Functor.Monoidal Tannaka
open scoped TensorProduct
universe u v w
variable (k : Type w) [Field k] {C : Type u} {D : Type*} [Category.{v} C] [Category* D]
    [FiniteTensorCategory k C] [TensorCategory k D] (F : C ⥤ D)
    [F.Additive] [F.Monoidal] [IsTensorFunctor k F] (G : Type*) [Group G]

/-- Tensor symmetries on the unit vectors of trivialized objects, with
a basis obtained by translating the universal vector. -/
structure KernelOrbit where
  move : G → ∀ {X}, tensorKernel F X → Module.End k (𝟙_ D ⟶ F.obj X)
  one : ∀ {X} (x : tensorKernel F X) p, move 1 x p = p
  mul : ∀ g h {X} (x : tensorKernel F X) p, move (g*h) x p = move g x (move h x p)
  natural : ∀ g {X Y} (x : tensorKernel F X) (y : tensorKernel F Y) (f : X ⟶ Y) p,
    move g y (p ≫ F.map f) = move g x p ≫ F.map f
  unit : ∀ g, move g (TensorFunctor.kernel k F).unit (ε F) = ε F
  tensor : ∀ g {X Y} (x : tensorKernel F X) (y : tensorKernel F Y) p q,
    move g ((TensorFunctor.kernel k F).tensor x y) ((λ_ _).inv ≫ (p ⊗ₘ q) ≫ μ F X Y) =
      (λ_ _).inv ≫ (move g x p ⊗ₘ move g y q) ≫ μ F X Y
  P : C
  trivial : tensorKernel F P
  point : 𝟙_ D ⟶ F.obj P
  represents : ∀ X, tensorKernel F X → Function.Bijective (fun f : P ⟶ X => point ≫ F.map f)
  basis : Module.Basis G k (𝟙_ D ⟶ F.obj P)
  orbit : ∀ g, basis g = move g trivial point

end CatLib
