/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-25 10:39:45 +08:00
-/
module

public import CatLib.Algebra.Cosimplicial.Marked

/-! # Strict alternation separates marked simplices

In dimensions zero, one and two the two double faces omitting (0,1)
and (0,2) contain an alternating subsequence of length n+2.
-/

@[expose] public section
noncomputable section
namespace CatLib.Cosimplicial
open CategoryTheory SimplexCategory Simplicial
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000

universe u v w
variable {R : Type*} [CommRing R]

variable {I J K T : SimplexCategory} {n : ℕ} {f : I ⟶ K} {g : J ⟶ K}

theorem Blocks.strict_lr (b : Blocks n f g) (i j) (e : f.toOrderHom i < g.toOrderHom j) :
    b.left (f.toOrderHom i) < b.right (g.toOrderHom j) := by
  have := b.left_even i
  have := b.right_odd j
  have w : ¬ b.right (g.toOrderHom j) < b.left (f.toOrderHom i) :=
    fun h => e.not_ge (b.rl i j h)
  omega

theorem Blocks.strict_rl (b : Blocks n f g) (i j) (e : g.toOrderHom j < f.toOrderHom i) :
    b.right (g.toOrderHom j) < b.left (f.toOrderHom i) := by
  have := b.left_even i
  have := b.right_odd j
  have w : ¬ b.left (f.toOrderHom i) < b.right (g.toOrderHom j) :=
    fun h => e.not_ge (b.lr i j h)
  omega

namespace Marked

def first (m : ℕ) : ⦋m⦌ ⟶ ⦋m+2⦌ := δ 0 ≫ δ 0
def second (m : ℕ) : ⦋m⦌ ⟶ ⦋m+2⦌ := δ 1 ≫ δ 0

lemma lower {m : ℕ} (a b : ⦋m⦌ ⟶ K) (z : K ⟶ T)
    {x y : ⦋m⦌ ⟶ T} (e : a ≫ z = x) (d : b ≫ z = y) (i j)
    (u : x.toOrderHom i < y.toOrderHom j) : a.toOrderHom i < b.toOrderHom j := by
  subst x y
  exact lt_of_not_ge fun h => u.not_ge (z.toOrderHom.monotone h)

theorem zero : Apart 0 (first 0) (second 0) := by
  intro K a b z e d h
  have h₀ := lower b a z d e 0 0 (by decide)
  rcases h with ⟨⟨k⟩⟩ | ⟨⟨k⟩⟩
  · exact (Nat.not_lt_zero _) ((k.strict_rl _ _ h₀).trans_le (k.left_le _))
  · exact (Nat.not_lt_zero _) ((k.strict_lr _ _ h₀).trans_le (k.right_le _))

theorem one : Apart 1 (first 1) (second 1) := by
  intro K a b z e d h
  have h₀ := lower b a z d e 0 0 (by decide)
  have h₁ := lower a b z e d 0 1 (by decide)
  change Linked 1 a b at h
  rcases h with ⟨⟨k⟩⟩ | ⟨⟨k⟩⟩
  · have := k.strict_rl _ _ h₀
    have := k.strict_lr _ _ h₁
    have := k.right_le 1
    omega
  · have := k.strict_lr _ _ h₀
    have := k.strict_rl _ _ h₁
    have := k.left_le 1
    omega

theorem two : Apart 2 (first 2) (second 2) := by
  intro K a b z e d h
  have h₀ := lower b a z d e 0 0 (by decide)
  have h₁ := lower a b z e d 0 1 (by decide)
  have h₂ := lower b a z d e 1 2 (by decide)
  change Linked 2 a b at h
  rcases h with ⟨⟨k⟩⟩ | ⟨⟨k⟩⟩
  · have := k.strict_rl _ _ h₀
    have := k.strict_lr _ _ h₁
    have := k.strict_rl _ _ h₂
    have := k.left_le 2
    omega
  · have := k.strict_lr _ _ h₀
    have := k.strict_rl _ _ h₁
    have := k.strict_lr _ _ h₂
    have := k.right_le 2
    omega

end Marked

end CatLib.Cosimplicial
