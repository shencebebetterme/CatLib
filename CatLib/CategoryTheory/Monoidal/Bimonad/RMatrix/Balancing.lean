/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-18 08:04:27 +08:00
-/
module

public import CatLib.CategoryTheory.Monoidal.Bimonad.RMatrix.Classification
public import CatLib.CategoryTheory.MonadElements

/-! # The balancing equation on generators -/

@[expose] public section
namespace CatLib.Bimonad
open CategoryTheory MonoidalCategory Functor.OplaxMonoidal
set_option backward.isDefEq.respectTransparency false
universe v u
variable {C : Type u} [Category.{v} C] [MonoidalCategory C]
open MonadAlgebras
variable {T : Monad C} [IsBimonad T]

namespace RMatrix
variable (r : RMatrix T) (t : Element T)

/-- Equation (59). Evaluating the inner switch and the two unary maps
on free algebras includes the three convolution products. -/
def Balanced : Prop := ∀ X Y : C,
  t.app (X ⊗ Y) ≫ δ T.toFunctor X Y =
    r.R.app X Y ≫ r.R.sharp.app (T.free.obj Y) (T.free.obj X) ≫
      (t.sharp.app (T.free.obj X) ⊗ₘ t.sharp.app (T.free.obj Y))

theorem balanced_iff : r.Balanced t ↔ ∀ M N : T.Algebra,
    t.sharp.app (M ⊗ N) = r.R.sharp.app M N ≫ r.R.sharp.app N M ≫
      (t.sharp.app M ⊗ₘ t.sharp.app N) := by
  constructor
  · intro h M N
    have e := congrArg (fun f => f ≫ (M.a ⊗ₘ N.a)) (h M.A N.A)
    have m : M.a ≫ t.sharp.app M = t.sharp.app (T.free.obj M.A) ≫ M.a :=
      t.sharp.naturality (action M)
    have n : N.a ≫ t.sharp.app N = t.sharp.app (T.free.obj N.A) ≫ N.a :=
      t.sharp.naturality (action N)
    have k : (N.a ⊗ₘ M.a) ≫ r.R.sharp.app N M =
        r.R.sharp.app (T.free.obj N.A) (T.free.obj M.A) ≫ (M.a ⊗ₘ N.a) :=
      r.R.sharp.natural (action N) (action M)
    erw [Category.assoc,Category.assoc,Category.assoc,tensorHom_comp_tensorHom,← m,← n,
      ← tensorHom_comp_tensorHom,← Category.assoc _ (M.a ⊗ₘ N.a),← k,
      Category.assoc (N.a ⊗ₘ M.a),← Category.assoc (r.R.app _ _)] at e
    exact e
  · intro h X Y
    have e := congrArg (fun f => (T.η.app X ⊗ₘ T.η.app Y) ≫ f)
      (h (T.free.obj X) (T.free.obj Y))
    erw [← Category.assoc (T.η.app X ⊗ₘ T.η.app Y) (r.R.sharp.app (T.free.obj X) (T.free.obj Y)),
      r.R.generators X Y] at e
    have u := extend_unit T X Y
    refine Eq.trans ?_ e
    change _ = _ ≫ t.app (T.obj X ⊗ T.obj Y) ≫ (T.free.obj X ⊗ T.free.obj Y).a
    erw [t.naturality_assoc (T.η.app X ⊗ₘ T.η.app Y),u]
    rfl

end RMatrix
end CatLib.Bimonad
