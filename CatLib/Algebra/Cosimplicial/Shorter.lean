/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-25 10:32:19 +08:00
-/
module

public import CatLib.Algebra.Cosimplicial.Bounds

/-! # Saving a block when a vertex is omitted

Give two consecutive ranks to the images at each vertex. At a vertex
only one image can meet, give that image a single rank and postpone
the next alternation to the following vertex.
-/

@[expose] public section
noncomputable section
namespace CatLib.Cosimplicial
open CategoryTheory SimplexCategory Simplicial
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000

universe u v w
variable {R : Type*} [CommRing R]

variable {I J K : SimplexCategory} {f : I ⟶ K} {g : J ⟶ K}

/-- Number the positions to the right of the marked vertex one step earlier. -/
def shorten {t : ℕ} (k z : Fin t) : ℕ := if z ≤ k then z.val else z.val - 1

def shorterBlocks (k : Fin (K.len+1))
    (hf : ∀ i, f.toOrderHom i = k → k.val % 2 = 0)
    (hg : ∀ j, g.toOrderHom j = k → k.val % 2 = 1) : Blocks K.len f g where
  left x := shorten k x + shorten k x % 2
  right x := shorten k x + 1 - shorten k x % 2
  left_le i := by
    have := hf i
    dsimp [shorten]
    split <;> omega
  right_le j := by
    have := hg j
    dsimp [shorten]
    split <;> omega
  left_even i := by omega
  right_odd j := by omega
  left_mono := by
    intro i j h
    have := f.toOrderHom.monotone h
    dsimp [shorten]
    split <;> split <;> omega
  right_mono := by
    intro i j h
    have := g.toOrderHom.monotone h
    dsimp [shorten]
    split <;> split <;> omega
  lr i j h := by
    have := hg j
    dsimp [shorten] at h
    split at h <;> split at h <;> omega
  rl i j h := by
    have := hf i
    dsimp [shorten] at h
    split at h <;> split at h <;> omega

theorem linked_of_skip (k : Fin (K.len+1)) (h : ∀ i, f.toOrderHom i ≠ k) :
    Linked K.len f g := by
  by_cases p : k.val % 2 = 0
  · exact Or.inr ⟨shorterBlocks k (fun _ _ => p) (fun i e => (h i e).elim)⟩
  · exact Or.inl ⟨shorterBlocks k (fun i e => (h i e).elim) (fun _ _ => by omega)⟩

theorem linked_face {m : ℕ} (i : Fin (m+2)) (g : J ⟶ ⦋m+1⦌) :
    Linked (m+1) (δ i) g :=
  linked_of_skip i (Fin.succAbove_ne i)

end CatLib.Cosimplicial
