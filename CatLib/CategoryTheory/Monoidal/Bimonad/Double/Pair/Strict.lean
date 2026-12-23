/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-23 17:48:14 +08:00
-/
module

public import CatLib.CategoryTheory.Monoidal.Bimonad.Double.Pair.Comparison
public import CatLib.CategoryTheory.Monoidal.Bimonad.Double.Pair.Hopf
public import CatLib.CategoryTheory.Monoidal.Bimonad.Double.CenterProduct
public import CatLib.CategoryTheory.Monoidal.StrictFunctor

/-! # Strict monoidality of the comparison for a pair -/

@[expose] public section
noncomputable section
namespace CatLib.HopfDouble
open CategoryTheory MonoidalCategory Category
set_option backward.isDefEq.respectTransparency false
universe v u
variable {C : Type u} [Category.{v} C] [MonoidalCategory C]

open Bimonad Functor.LaxMonoidal

omit [MonoidalCategory C] in
theorem identity_of_separated {D : Type*} [Category.{v} D] {G : D ⥤ C}
    [G.Faithful] (h : Cross.Separated G) {M N : D} (f : M ⟶ N)
    (e : G.obj M = G.obj N) (p : G.map f = eqToHom e) : IsIdentityMap f :=
  ⟨h f e p,G.map_injective (by rw [p,eqToHom_map])⟩

namespace Centralizer
variable {T : Monad C} [IsBimonad T]

theorem separated : Cross.Separated (Object.forget T.toFunctor) := by
  rintro ⟨X,p,u,v⟩ ⟨Y,q,w,t⟩ f e h
  change X = Y at e
  subst Y
  change f.f = 𝟙 X at h
  have g : p = q := by
    ext A
    have d : f.f ▷ A ≫ q.app A = p.app A ≫ T.obj A ◁ f.f := f.comm A
    simpa [h] using d.symm
  subst q
  rfl

theorem strict [RightRigidCategory C] (P : Centralizer T.toFunctor) :
    StrictMonoidal P.toCenter where
  unit := identity_of_separated (separated (T := T)) _ rfl rfl
  tensor _ _ := identity_of_separated (separated (T := T)) _ rfl rfl

end Centralizer
namespace Pair
open Bimonad MonadAlgebras
variable {T : Monad C} {Q : Monad T.Algebra}
local notation "U" => T.forget
variable [IsBimonad T] [RightRigidCategory C] [RigidCategory T.Algebra]
set_option maxHeartbeats 550000
variable (P : Centralizer (cross Q.toFunctor))
local notation "p₀" => lifted P
local notation "H" => Cross.product T Q
variable [IsBimonad Q]
open scoped Centralizer

theorem comparison_strict : StrictMonoidal (comparison P) where
  unit := identity_of_separated (Cross.separated (double P)) _ rfl (comp_id _)
  tensor _ _ := identity_of_separated (Cross.separated (double P)) _ rfl (comp_id _)

local notation "E₀" => IsoCat.toEquivalence (Functor.asIsomorphism (comparison P))

local instance monoidalForward : (E₀).functor.Monoidal :=
  inferInstanceAs (comparison P).Monoidal

instance isoMonoidal : (iso P).functor.Monoidal :=
  letI := (E₀).inverseMonoidal
  inferInstanceAs ((E₀).inverse ⋙ (lifted P).toCenter).Monoidal

theorem strict : StrictMonoidal (iso P).functor := by
  let := (E₀).inverseMonoidal
  exact StrictMonoidal.comp (F := (E₀).inverse) (G := (lifted P).toCenter)
    (StrictMonoidal.inverse (comparison P).asIsomorphism (comparison_strict P))
    (Centralizer.strict (lifted P))

end Pair
end CatLib.HopfDouble
