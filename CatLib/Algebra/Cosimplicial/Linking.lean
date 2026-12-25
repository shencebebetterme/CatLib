/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-25 10:15:35 +08:00
-/
module

public import Mathlib.AlgebraicTopology.SimplicialObject.Basic
public import Mathlib.Algebra.Category.AlgCat.Basic
public import Mathlib.Algebra.Category.Grp.Basic

/-! # Alternating blocks of two monotone maps

Davydov, [*Twisting of monoidal structures*](https://arxiv.org/abs/q-alg/9703001), §4.
Number the blocks from zero. Values of the first map receive even labels,
those of the second odd labels. Assigning labels on the images rather than
on the domain keeps repeated values together. The bound is on the number of
changes, so empty blocks are immaterial.
-/

@[expose] public section
noncomputable section
namespace CatLib.Cosimplicial
open CategoryTheory SimplexCategory
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000

universe u v w
variable {R : Type*} [CommRing R]

variable {I J K : SimplexCategory}

/-- A decomposition into at most `r+1` alternating blocks, starting with the first image. -/
structure Blocks (r : ℕ) (f : I ⟶ K) (g : J ⟶ K) where
  left : Fin (K.len+1) → ℕ
  right : Fin (K.len+1) → ℕ
  left_le (i) : left (f.toOrderHom i) ≤ r
  right_le (j) : right (g.toOrderHom j) ≤ r
  left_even (i) : left (f.toOrderHom i) % 2 = 0
  right_odd (j) : right (g.toOrderHom j) % 2 = 1
  left_mono : Monotone (fun i => left (f.toOrderHom i))
  right_mono : Monotone (fun j => right (g.toOrderHom j))
  lr (i j) : left (f.toOrderHom i) < right (g.toOrderHom j) →
    f.toOrderHom i ≤ g.toOrderHom j
  rl (i j) : right (g.toOrderHom j) < left (f.toOrderHom i) →
    g.toOrderHom j ≤ f.toOrderHom i

/-- The linking coefficient is at most `r`. Either image can come first. -/
def Linked (r : ℕ) (f : I ⟶ K) (g : J ⟶ K) : Prop :=
  Nonempty (Blocks r f g) ∨ Nonempty (Blocks r g f)

variable {r s : ℕ} {f : I ⟶ K} {g : J ⟶ K}

def Blocks.weaken (x : Blocks r f g) (h : r ≤ s) : Blocks s f g where
  __ := x
  left_le i := (x.left_le i).trans h
  right_le j := (x.right_le j).trans h

theorem Linked.symm (h : Linked r f g) : Linked r g f := Or.symm h

theorem Linked.mono (h : Linked r f g) (e : r ≤ s) : Linked s f g :=
  h.imp (Nonempty.map fun x => x.weaken e) (Nonempty.map fun x => x.weaken e)

/-- One change means that the two images are ordered. -/
theorem Blocks.ordered (x : Blocks 1 f g) :
    f.toOrderHom ⊤ ≤ g.toOrderHom ⊥ := by
  apply x.lr
  have := x.left_le ⊤
  have := x.right_le ⊥
  have := x.left_even ⊤
  have := x.right_odd ⊥
  omega

def orderedBlocks (h : f.toOrderHom ⊤ ≤ g.toOrderHom ⊥) : Blocks 1 f g where
  left _ := 0
  right _ := 1
  left_le _ := by decide
  right_le _ := le_rfl
  left_even _ := rfl
  right_odd _ := rfl
  left_mono := monotone_const
  right_mono := monotone_const
  lr i j _ := (f.toOrderHom.monotone (le_top : i ≤ ⊤)).trans
    (h.trans (g.toOrderHom.monotone (bot_le : ⊥ ≤ j)))
  rl _ _ h := by contradiction

theorem linked_one_iff : Linked 1 f g ↔
    f.toOrderHom ⊤ ≤ g.toOrderHom ⊥ ∨ g.toOrderHom ⊤ ≤ f.toOrderHom ⊥ := by
  constructor
  · exact Or.imp (fun ⟨x⟩ => x.ordered) (fun ⟨x⟩ => x.ordered)
  · exact Or.imp (fun h => ⟨orderedBlocks h⟩) (fun h => ⟨orderedBlocks h⟩)

/-- Davydov's cutoff in the definition of `n`-commutativity. -/
def cutoff (n : ℕ) : ℕ := if n < 3 then n else 2*n-1

/-- The condition on a cosimplicial algebra, tested on two maps with common source
as in Proposition 2. -/
def CommutativeTo (n : ℕ) (E : CosimplicialObject (AlgCat.{u} R)) : Prop :=
  ∀ {I K : SimplexCategory} (f g : I ⟶ K), Linked (cutoff n) f g →
    ∀ x y : E.obj I, Commute (E.map f x) (E.map g y)

/-- The same condition on a cosimplicial group. -/
def GroupCommutativeTo (n : ℕ) (A : CosimplicialObject GrpCat.{u}) : Prop :=
  ∀ {I K : SimplexCategory} (f g : I ⟶ K), Linked (cutoff n) f g →
    ∀ x y : A.obj I, Commute (A.map f x) (A.map g y)

end CatLib.Cosimplicial
