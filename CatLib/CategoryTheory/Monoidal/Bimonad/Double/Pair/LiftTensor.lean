/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-23 17:33:17 +08:00
-/
module

public import CatLib.CategoryTheory.Monoidal.Bimonad.Double.Pair.LiftMonad
public import CatLib.CategoryTheory.Monoidal.Bimonad.Double.CentralizerBimonad
public import CatLib.CategoryTheory.Monoidal.Bimonad.Cross.Product

/-! # Tensor comparison for the lift of a pair -/

@[expose] public section
noncomputable section
namespace CatLib.HopfDouble
open CategoryTheory MonoidalCategory Category
set_option backward.isDefEq.respectTransparency false
universe v u
variable {C : Type u} [Category.{v} C] [MonoidalCategory C]
namespace Pair
open Bimonad MonadAlgebras
variable {T : Monad C} {Q : Monad T.Algebra}
local notation "U" => T.forget
local notation "F" => T.free
variable [IsBimonad T] [RightRigidCategory C] [RigidCategory T.Algebra]
set_option maxHeartbeats 550000
variable (P : Centralizer (cross Q.toFunctor))
local notation "p₀" => lifted P
local notation "H" => Cross.product T Q
open Centralizer

omit [IsBimonad T] [MonoidalCategory C] [RightRigidCategory C] [RigidCategory T.Algebra] in
theorem product_unit (A : C) :
    (H).η.app A = T.η.app A ≫ (Q.η.app (T.free.obj A)).f :=
  by simpa only [Monad.adj_unit] using! T.adj.comp_unit_app Q.adj A

omit [IsBimonad T] [MonoidalCategory C] [RightRigidCategory C] [RigidCategory T.Algebra] in
theorem product_mul (A : C) :
    (H).μ.app A = (Q.map (action (Q.obj (T.free.obj A)))).f ≫ (Q.μ.app (T.free.obj A)).f :=
  by
    have w := T.adj.comp_counit_app Q.adj (Q.free.obj (T.free.obj A))
    rw [Monad.adj_counit,Monad.adj_counit] at w
    exact congrArg (Q.forget ⋙ T.forget).map w

theorem lifted_counit :
    ((p₀).counit).f = counit (T := H) P := by
  apply (P (𝟙_ C)).hom_ext
  intro A
  have h := congrArg T.forget.map ((p₀).counit_spec (T.free.obj A))
  change (((p₀) (𝟙_ T.Algebra)).part.app (T.free.obj A)).f ≫
      (Q.obj (T.free.obj A)).A ◁ (p₀).counit.f =
      (λ_ (T.obj A)).hom ≫ (Q.η.app (T.free.obj A)).f ≫ (ρ_ _).inv at h
  erw [counit_spec (T := H) P,← lifted_free (𝟙_ T.Algebra) P A,assoc,h,
    leftUnitor_naturality_assoc]
  rw [emptyPass]
  dsimp only
  rw [product_unit,assoc]
  rfl

theorem stack_free (M N : T.Algebra) (A : C) :
    (M.A ⊗ N.A) ◁ T.η.app A ≫
      ((stack (T := Q) ((p₀) M).part ((p₀) N).part).app (T.free.obj A)).f =
        (stack (T := H) (P M.A).part (P N.A).part).app A := by
  rw [stack_horizontal,stack_horizontal]
  let L := Q.obj (T.free.obj A)
  let f := ((p₀) M).part.app L
  let g := ((p₀) N).part.app (T.free.obj A)
  change _ ≫ horizontal (f.f ≫ (Q.μ.app (T.free.obj A)).f ▷ (P M.A).obj) g.f = _
  have t : N.A ◁ T.η.app A ≫ g.f = (P N.A).part.app A := lifted_free _ _ _
  have e : f.f ≫ (Q.μ.app (T.free.obj A)).f ▷ (P M.A).obj =
      (P M.A).part.app ((H).obj A) ≫ (H).μ.app A ▷ (P M.A).obj := by
    rw [product_mul,comp_whiskerRight,← assoc]
    rfl
  rw [e,← t]
  unfold horizontal
  monoidal

theorem lifted_delta (M N : T.Algebra) :
    ((p₀).delta M N).f = delta (T := H) P M.A N.A := by
  apply (P (M.A ⊗ N.A)).hom_ext
  intro A
  have h := congrArg T.forget.map ((p₀).delta_spec M N (T.free.obj A))
  change (((p₀) (M ⊗ N)).part.app (T.free.obj A)).f ≫
      (Q.obj (T.free.obj A)).A ◁ ((p₀).delta M N).f = _ at h
  erw [delta_spec (T := H) P,← lifted_free (M ⊗ N) P A,assoc,h]
  exact stack_free P M N A

end Pair
end CatLib.HopfDouble
