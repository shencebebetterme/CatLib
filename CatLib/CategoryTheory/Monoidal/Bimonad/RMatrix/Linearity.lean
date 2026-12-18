/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-18 07:59:05 +08:00
-/
module

public import CatLib.CategoryTheory.Monoidal.Bimonad.RMatrix.Exchange

/-! # The linearity condition for an R-matrix -/

@[expose] public section
namespace CatLib.Bimonad
open CategoryTheory MonoidalCategory Functor.OplaxMonoidal
set_option backward.isDefEq.respectTransparency false
universe v u
variable {C : Type u} [Category.{v} C] [MonoidalCategory C]
open MonadAlgebras
variable {T : Monad C} [IsBimonad T]

namespace Exchange
variable (R : Exchange T)

/-- Equation (55). -/
def Linear : Prop := ∀ X Y : C,
  δ T.toFunctor X Y ≫ R.app (T.obj X) (T.obj Y) ≫ (T.μ.app Y ⊗ₘ T.μ.app X) =
    T.map (R.app X Y) ≫ δ T.toFunctor (T.obj Y) (T.obj X) ≫ (T.μ.app Y ⊗ₘ T.μ.app X)

theorem linear_iff : R.Linear ↔ ∀ M N : T.Algebra,
    T.map (R.sharp.app M N) ≫ (N ⊗ M).a = (M ⊗ N).a ≫ R.sharp.app M N := by
  constructor
  · intro h M N
    have e := congrArg (fun f => f ≫ (N.a ⊗ₘ M.a)) (h M.A N.A)
    simp only [Category.assoc,tensorHom_comp_tensorHom,N.assoc,M.assoc] at e
    change T.map (R.app M.A N.A ≫ (N.a ⊗ₘ M.a)) ≫ δ T.toFunctor N.A M.A ≫ (N.a ⊗ₘ M.a) =
      (δ T.toFunctor M.A N.A ≫ (M.a ⊗ₘ N.a)) ≫ R.app M.A N.A ≫ (N.a ⊗ₘ M.a)
    rw [T.map_comp,Category.assoc,← δ_natural_assoc,tensorHom_comp_tensorHom,Category.assoc,
      R.natural_assoc,tensorHom_comp_tensorHom]
    exact e.symm
  · intro h X Y
    have e := congrArg (fun f => T.map (T.η.app X ⊗ₘ T.η.app Y) ≫ f) (h (T.free.obj X) (T.free.obj Y))
    have u := extend_unit T X Y
    erw [← T.map_comp_assoc,← Category.assoc (T.map _) (T.free.obj X ⊗ T.free.obj Y).a,u] at e
    change T.map (R.sharp.flat.app X Y) ≫ _ = _ at e
    rw [R.sharp_flat] at e
    exact e.symm

end Exchange
end CatLib.Bimonad
