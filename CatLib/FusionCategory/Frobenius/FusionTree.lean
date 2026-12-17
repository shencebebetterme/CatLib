/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-14 04:46:25 +08:00
-/
module

public import CatLib.FusionCategory.Frobenius.TreeJoin
public import CatLib.FusionCategory.Frobenius.TreeComparison
import Mathlib.Tactic.DeriveCountable

/-! # All parenthesized tensor words of simple labels

The unit can be a simple label. Keeping the word, rather than only its
value in the category, makes the indexing of the Hom spaces independent
of accidental equalities between products.
-/

@[expose] public section
noncomputable section
namespace CatLib.Frobenius
open CategoryTheory MonoidalCategory Limits Semisimple FusionCenter Module TreeFrame
open scoped NNReal Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000

inductive FusionTree (I : Type) where
  | leaf (i : I)
  | node (x y : FusionTree I)
  deriving Countable

namespace FusionTree
variable {C : Type*} [Category* C] {I : Type} [Fintype I] {L : I → C}
    {v : I → I → I → Type} [∀ i j l, Fintype (v i j l)]

@[reducible] def obj [MonoidalCategory C] (L : I → C) : FusionTree I → C
  | leaf i => L i
  | node x y => x.obj L ⊗ y.obj L

def slots (v : I → I → I → Type) : FusionTree I → I → Type
  | leaf i => fun j => PLift (j = i)
  | node x y => Paths (slots v x) (slots v y) v

instance slotsFinite (x : FusionTree I) : ∀ i, Fintype (x.slots v i) := by
  induction x with
  | leaf i =>
    intro j
    change Fintype (PLift (j = i))
    infer_instance
  | node x y hx hy =>
    intro j
    change Fintype (Paths (x.slots v) (y.slots v) v j)
    infer_instance

def initial [Preadditive C] (L : I → C) (v : I → I → I → Type)
    [∀ i j l, Fintype (v i j l)] (i : I) :
    TreeFrame L (L i) ((leaf i).slots v) where
  col j t := eqToHom (congrArg L (show PLift (j = i) from t).down)
  row j t := eqToHom (congrArg L (show PLift (j = i) from t).down.symm)
  diag j t := by simp
  off j t u h := (h (@Subsingleton.elim (PLift (j = i)) _ t u)).elim
  total := by
    rw [Finset.sum_eq_single i]
    · let a : (leaf i).slots v i := PLift.up rfl
      rw [Finset.sum_eq_single a]
      · simp
      · intro b _ hb
        exact (hb (@Subsingleton.elim (PLift (i = i)) _ b a)).elim
      · simp
    · intro j _ hj
      apply Finset.sum_eq_zero
      intro t _
      exact (hj (show PLift (j = i) from t).down).elim
    · simp

variable (k : Type*) [Field k] [FusionCategory k C] [∀ i, Simple (L i)]

def frame (hl : Function.Injective (fun i => SimpleClass.of (L i)))
    (u : ∀ i j, TreeFrame L (L i ⊗ L j) (v i j)) :
    ∀ x : FusionTree I, TreeFrame L (x.obj L) (x.slots v)
  | leaf i => initial L v i
  | node x y => (frame hl u x).join k hl (frame hl u y) u

end FusionTree
end CatLib.Frobenius
