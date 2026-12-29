/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-29 12:08:51 +08:00
-/
module

public import CatLib.CategoryTheory.Monoidal.TensorChainComparison
public import Mathlib.CategoryTheory.Linear.LinearFunctor

/-! # Scalar pentagons under tensor chain comparisons
-/

@[expose] public section
noncomputable section
namespace CatLib.TensorChain.Comparison

open CategoryTheory
set_option backward.isDefEq.respectTransparency false
variable {k : Type*} [Field k]
    {ι : Type*} [Preorder ι] {x D : TensorChain ι} (j : x.Comparison D)
    {a b c d e : ι} {p : a ≤ b} {q : b ≤ c} {r : c ≤ d} {s : d ≤ e}

local notation "I₀" => p.trans (q.trans (r.trans s))
local notation "F₀" => j.F I₀

/-- The scalar pentagon is preserved and reflected by a comparison
which is faithful and linear on the long edge. -/
theorem pentagon_iff_units_smul [(F₀).Faithful]
    [Preadditive (x.Obj I₀)] [Preadditive (D.Obj I₀)]
    [Linear k (x.Obj I₀)] [Linear k (D.Obj I₀)] [(F₀).Linear k] (t : kˣ)
     (W : x.Obj p) (X : x.Obj q) (Y : x.Obj r) (Z : x.Obj s) :
    x.right (x.α W X Y) Z ≫ x.α W (x.tensor X Y) Z ≫ x.left W (x.α X Y Z) =
      t • (x.α (x.tensor W X) Y Z ≫ x.α W X (x.tensor Y Z)) ↔
    D.right (D.α ((j.F p).obj W) ((j.F q).obj X) ((j.F r).obj Y)) ((j.F s).obj Z) ≫
        D.α ((j.F p).obj W) (D.tensor ((j.F q).obj X) ((j.F r).obj Y)) ((j.F s).obj Z) ≫
        D.left ((j.F p).obj W) (D.α ((j.F q).obj X) ((j.F r).obj Y) ((j.F s).obj Z)) =
      t • (D.α (D.tensor ((j.F p).obj W) ((j.F q).obj X)) ((j.F r).obj Y) ((j.F s).obj Z) ≫
        D.α ((j.F p).obj W) ((j.F q).obj X) (D.tensor ((j.F r).obj Y) ((j.F s).obj Z))) := by
  simpa only [Linear.comp_units_smul, Category.comp_id] using
    j.pentagon_iff_central W X Y Z (fun X => t • 𝟙 X) (fun X => t • 𝟙 X)
      (by intro X; rw [Functor.map_units_smul, CategoryTheory.Functor.map_id])
      (by intros; rw [Linear.units_smul_comp, Linear.comp_units_smul,
                        Category.id_comp, Category.comp_id])

end CatLib.TensorChain.Comparison
