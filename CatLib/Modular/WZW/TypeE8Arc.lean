/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-14 22:05:04 +08:00
-/
module

public import CatLib.Modular.WZW.TypeE8Position

/-! # The upper arc in the E₈ row

The preferred level-raising shifts precede all other positive shifts
on the arc, up to one exceptional equality at the fork. Two preferred
shifts collide only for the pair of vertices 6 and 7.
-/

@[expose] public section
namespace CatLib.WZW.TypeE8
open DynkinType
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3000000
set_option maxRecDepth 4096
set_option synthInstance.maxSize 8192
variable {k : ℕ}

theorem position_strict (a : Weight .E₈ k)
    (i : Fin 120) (hi : i ∈ newIndices a) (hi0 : i ≠ 0) (hi9 : i.val ≤ 9)
    (j : Fin 120) (hj : ∀ q, 0 ≤ a.degree q + eps j q) (hn : j ∉ newIndices a)
    (hne : ¬ (i = 9 ∧ j = 6 ∧ a.val 1 = 2)) :
    position a.val j < position a.val i := by
  have hj0 : j ≠ 0 := fun h => hn (h.symm ▸ zero_mem_newIndices a)
  by_contra! h
  rcases position_dichotomy a i hi hi0 hi9 j hj hj0 h with rfl |
    ⟨rfl,rfl,h2⟩ | ⟨rfl,rfl,h1⟩ | ⟨rfl,rfl,h1,h2⟩
  · exact hn hi
  all_goals
    rw [mem_newIndices] at hi hn
    norm_num at hi hn
    omega

theorem new_dominant (a : Weight .E₈ k) (i : Fin 120) (h : i ∈ newIndices a) :
    ∀ q, 0 ≤ a.degree q + eps i q := by
  rw [mem_newIndices] at h
  rcases h with rfl | ⟨rfl,h7⟩ | ⟨rfl,_,h6⟩ | ⟨rfl,_,_,h5⟩ | ⟨rfl,_,_,_,h4⟩ |
    ⟨rfl,_,_,_,_,h3⟩ | ⟨rfl,_,_,_,_,_,h1⟩ | ⟨rfl,_,_,_,_,_,h2⟩ |
    ⟨rfl,_,_,_,_,_,_,h0⟩ | ⟨rfl,_,_,_,_,_,_,h7⟩
  all_goals
    intro q
    change Fin 8 at q
    fin_cases q <;> simp [Weight.degree,eps_0,eps_1,eps_2,eps_3,eps_4,eps_5,eps_6,
      eps_7,eps_9,eps_23] <;> omega

theorem position_new_eq (a : Weight .E₈ k) (i j : Fin 120)
    (hi : i ∈ newIndices a) (hj : j ∈ newIndices a) (hi9 : i.val ≤ 9) (hj9 : j.val ≤ 9)
    (he : position a.val i = position a.val j) :
    i = j ∨ i = 6 ∧ j = 7 ∨ i = 7 ∧ j = 6 := by
  by_cases e : i = j
  · exact Or.inl e
  have hi0 : i ≠ 0 := by
    rintro rfl
    exact (position_lt_top a j (Ne.symm e)).ne he.symm
  have hj0 : j ≠ 0 := by
    rintro rfl
    exact (position_lt_top a i e).ne he
  have h := position_dichotomy a i hi hi0 hi9 j (new_dominant a j hj) hj0 he.le
  have h' := position_dichotomy a j hj hj0 hj9 i (new_dominant a i hi) hi0 he.ge
  omega

end CatLib.WZW.TypeE8
