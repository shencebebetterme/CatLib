/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 11:39:27 +08:00
-/
module

public import CatLib.TwoCategory.Modules.Basic
public import CatLib.TensorCategory.Module.FiniteProduct

/-! # Finite dependent products of finite semisimple module categories -/

@[expose] public section
noncomputable section
namespace CatLib.TwoCategory.ModCat
open CategoryTheory MonoidalCategory
open scoped CategoryTheory.PiAbelian

universe v u

/-- The product has pointwise action and includes the empty family. -/
def pi {k : Type*} [Field k] {C : Type*} [Category.{v} C] [Abelian C]
    [Linear k C] [MonoidalCategory C] {I : Type} [Finite I]
    (D : I → ModCat.{v,u} k C) : ModCat.{v,u} k C :=
  of k C (∀ i, D i) (PiAbelian.semisimple k (fun i => (D i).semisimple))

end CatLib.TwoCategory.ModCat
