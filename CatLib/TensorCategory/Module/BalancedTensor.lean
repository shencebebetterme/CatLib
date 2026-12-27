/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-27 16:54:34 +08:00
-/
module

public import CatLib.TensorCategory.Module.BalancedChange
public import CatLib.CategoryTheory.Monoidal.CenterComparison

/-! # Monoidal balance

The two middle actions are obtained by restricting the regular actions
along functors into the centers. Their half-braidings express compatibility
of the balancing with tensor product in either factor.

See Kong–Zheng, *The center functor is fully faithful*, §3, and
quantum-topology R964 (4934c65).
-/

@[expose] public section
namespace CatLib.BalancedBifunctor
open CategoryTheory MonoidalCategory Functor.LaxMonoidal
open scoped MonoidalLeftAction MonoidalRightAction CategoryTheory.Prod
set_option backward.isDefEq.respectTransparency false
variable {D M N P : Type*} [Category* D] [Category* M] [Category* N] [Category* P]
    [MonoidalCategory D] [MonoidalCategory M] [MonoidalCategory N] [MonoidalCategory P]
    (R : D ⥤ Center M) (L : D ⥤ Center N) [R.Monoidal] [L.Monoidal]

/-- The tensorators commute with balancing in each of the two factors. -/
def TensorCompatible (B : @BalancedBifunctor D M N P _ _ _ _ _
    (RestrictAction.right (R ⋙ Center.forget M) M)
    (RestrictAction.action (L ⋙ Center.forget N) N))
    [Functor.Monoidal (@BalancedBifunctor.toFunctor D M N P _ _ _ _ _
      (RestrictAction.right (R ⋙ Center.forget M) M)
      (RestrictAction.action (L ⋙ Center.forget N) N) B)] : Prop := by
  letI := RestrictAction.right (R ⋙ Center.forget M) M
  letI := RestrictAction.action (L ⋙ Center.forget N) N
  exact (∀ (x y : M) (d : D) (u v : N),
    (B.balance x d u).hom ▷ B.toFunctor.obj (y,v) ≫ μ B.toFunctor (x,(L.obj d).1 ⊗ u) (y,v) =
      μ B.toFunctor (x ⊗ (R.obj d).1,u) (y,v) ≫
        B.toFunctor.map (((α_ x (R.obj d).1 y).hom ≫ x ◁ ((R.obj d).2.β y).hom ≫
          (α_ x y (R.obj d).1).inv) ×ₘ 𝟙 (u ⊗ v)) ≫
        (B.balance (x ⊗ y) d (u ⊗ v)).hom ≫
        B.toFunctor.map (𝟙 (x ⊗ y) ×ₘ (α_ (L.obj d).1 u v).inv)) ∧
  (∀ (x y : M) (d : D) (u v : N),
    B.toFunctor.obj (x,u) ◁ (B.balance y d v).hom ≫ μ B.toFunctor (x,u) (y,(L.obj d).1 ⊗ v) =
      μ B.toFunctor (x,u) (y ⊗ (R.obj d).1,v) ≫
        B.toFunctor.map ((α_ x y (R.obj d).1).inv ×ₘ 𝟙 (u ⊗ v)) ≫
        (B.balance (x ⊗ y) d (u ⊗ v)).hom ≫
        B.toFunctor.map (𝟙 (x ⊗ y) ×ₘ ((α_ (L.obj d).1 u v).inv ≫
          ((L.obj d).2.β u).hom ▷ v ≫ (α_ u (L.obj d).1 v).hom)))

end CatLib.BalancedBifunctor
