/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-14 21:42:21 +08:00
-/
module

public import CatLib.Modular.WZW.TypeE7Endpoints
public import CatLib.Modular.WZW.TypeE7Layer

/-! # Solving the ordinary E₇ minuscule rows -/

@[expose] public section
noncomputable section
namespace CatLib.WZW.TypeE7
open DynkinType CategoryTheory MonoidalCategory Limits
open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000
attribute [local instance] Abelian.hasFiniteBiproducts
variable {k : ℕ} (hk : 1 ≤ k)
local notation "V" => vector hk
local notation "L" => Weight E₇ k
local notation "W" => Weight E₇ (k+1)
local notation "N" => 2 * E₇.shiftedLevel k

private theorem outside_zero (a : L) (x : W) (j : Fin 28)
    (h : x.degree = a.degree + eps j) (hj : j ≠ 0)
    (hne : gap a j ≠ ((N : ℕ) : ℤ)) : Outside a 0 x := by
  have hl : 0 < gap a j := sub_pos.mpr (position_top a j hj).1
  have hh : gap a j < 4 * (E₇.shiftedLevel k : ℤ) := (position_top a j hj).2
  have hz : gap a 0 = 0 := sub_self _
  rcases lt_or_gt_of_ne hne with lt|gt
  · exact outside_up a 0 x j h (by omega) lt
  refine ⟨(gap a j - ((N : ℕ) : ℤ)).toNat,by omega,Or.inr (by omega),?_⟩
  rw [ratio_pow a x j h,← zpow_natCast, Int.toNat_of_nonneg (by omega),
    zpow_sub₀ (v_ne_zero k),zpow_natCast,(v_primitive k).pow_eq_one,div_one]

theorem solved_single (a : L) (b : Before hk a)
    (h : ∀ i, i ∈ newIndices a → i = 0) : Solved hk a := by
  intro m f e x
  have hj : gap a 0 < (N : ℕ) := by
    have := E₇.shiftedLevel_pos k
    unfold gap
    omega
  refine arc_row hk a 0 hj f e ?_ x
  intro w hw
  obtain ⟨i,he⟩ := b.positive hk f e w hw
  by_cases hi : i = 0
  · exact Or.inl (Or.inl (hi ▸ he))
  by_cases eq : gap a i = ((N : ℕ) : ℤ)
  · exact Or.inl (Or.inr (Or.inr ⟨i,Or.inl ⟨rfl,eq⟩,he⟩))
  exact Or.inr ⟨outside_zero a w i he hi eq,
    edge_nonpos hk a f e (b.accurate hk) w (b.known hk w i he (fun hn => hi (h i hn))) (true,i) he⟩

private theorem new_pair (a : L) (i j : Fin 28)
    (hi : i ∈ newIndices a) (hj : j ∈ newIndices a)
    (hi0 : i ≠ 0) (hj0 : j ≠ 0) (hne : j ≠ i)
    (h₁ : 11 ∉ newIndices a) (h₂ : 12 ∈ newIndices a → a.val 1 ≠ 1) :
    position a.val j = position a.val i := by
  have big (m : Fin 28) (hm : m ∈ newIndices a) : m ≠ 11 ∧ (m = 12 → a.val 1 ≠ 1) :=
    ⟨fun he => h₁ (he ▸ hm),fun he => h₂ (he ▸ hm)⟩
  have bi := big i hi
  have bj := big j hj
  rw [mem_newIndices] at hi hj
  have he : ((i = 5 ∧ j = 6) ∨ (i = 6 ∧ j = 5)) ∧ a.val 1 = 1 ∧ a.val 2 = 1 := by
    grind (splits := 24) only
  rcases he with ⟨⟨rfl,rfl⟩|⟨rfl,rfl⟩,h₁',h₂'⟩ <;>
    norm_num [position,twicePair,simpleCoeff,h₁',h₂'] <;> ring

theorem solved_regular (a : L) (b : Before hk a)
    (h₁ : 11 ∉ newIndices a) (h₂ : 12 ∈ newIndices a → a.val 1 ≠ 1) :
    Solved hk a := by
  by_cases h : ∀ i, i ∈ newIndices a → i = 0
  · exact solved_single hk a b h
  push Not at h
  obtain ⟨i,hi,hi0⟩ := h
  have hi11 : i ≠ 11 := fun e => h₁ (e ▸ hi)
  have hl : a.val 6 < 5 := by rw [mem_newIndices] at hi; omega
  intro m f e x
  refine arc_row hk a i (gap_lt a hl i) f e ?_ x
  intro w hw
  obtain ⟨j,he⟩ := b.positive hk f e w hw
  by_cases hj : j = 0
  · exact Or.inl (Or.inl (hj ▸ he))
  by_cases hji : j = i
  · exact Or.inl (Or.inr (Or.inl (hji ▸ he)))
  rcases position_other a w i j hi hi0 hi11 he hj hji with lt|⟨eq,ht⟩|⟨rfl,_,ht⟩
  · have hn : j ∉ newIndices a := fun h => lt.ne (new_pair a i j hi h hi0 hj hji h₁ h₂)
    have hg := gap_nonneg a i
    have lo : (gap a i).toNat < gap a j := by unfold gap at *; omega
    exact Or.inr ⟨outside_up a i w j he lo (gap_lt a hl j),
      edge_nonpos hk a f e (b.accurate hk) w (b.known hk w j he hn) (true,j) he⟩
  · exact Or.inl (Or.inr (Or.inr ⟨j,Or.inr ⟨ht,eq⟩,he⟩))
  exact (h₂ hi ht).elim

end CatLib.WZW.TypeE7
