/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-29 12:43:20 +08:00
-/
module

public import CatLib.CategoryTheory.Monoidal.Nerve
public import Mathlib.AlgebraicTopology.SimplicialSet.Basic

/-! # Simplicial sets of weakly unital monoidal simplices
-/

@[expose] public section
noncomputable section
namespace CatLib.MonoidalSimplex

open CategoryTheory Simplicial Opposite
universe u v
variable {B : Type u} [Category.{v} B] [MonoidalCategory B] {m n : ℕ}

/-- The simplicial set on which the unnormalised cochains are evaluated. -/
def nerve (B : Type u) [Category.{v} B] [MonoidalCategory B] : SSet.{max u v} where
  obj n := MonoidalSimplex B n.unop.len
  map f := ↾fun x => x.reindex f.unop.toOrderHom

theorem nerve_δ (i : Fin (n+2)) (x : MonoidalSimplex B (n+1)) :
    (nerve B).δ i x = x.face i := rfl

/-- The simplicial map induced by a strong monoidal functor. -/
def nerveMap {C : Type u} [Category.{v} C] [MonoidalCategory C]
    (F : B ⥤ C) [F.Monoidal] : nerve B ⟶ nerve C where
  app _ := ↾fun x => x.map F

end CatLib.MonoidalSimplex
