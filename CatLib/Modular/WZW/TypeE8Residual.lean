/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-14 22:17:53 +08:00
-/
module

public import CatLib.Modular.WZW.TypeE8Transfer

/-! # Reducing the exceptional adjoint rows to two five-term calculations -/

@[expose] public section
noncomputable section
namespace CatLib.WZW.TypeE8
open DynkinType
open CategoryTheory MonoidalCategory Limits QuantumGroup QuantumGroup.Lusztig FusionCenter
open scoped Classical TensorProduct
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2400000
set_option maxRecDepth 3900
attribute [local instance] Abelian.hasFiniteBiproducts
variable {k : ℕ} (hk : 2 ≤ k)
local notation "V" => adjoint hk
local notation "L" => Weight E₈ k
local notation "W" => Weight E₈ (k+1)
local notation "K" => le_trans (by decide : 1 ≤ 2) hk
local notation "C" => E₈.TypeOneModules k

private theorem fork_candidates : ∀ i : Fin 120,
    (∀ j, 0 ≤ (![1,1,0,0,0,0,0,0] : Fin 8 → ℤ) j + eps i j) →
      i = 0 ∨ i = 6 ∨ i = 9 ∨ i = 10 ∨ i = 77 ∨ i = 24 ∨ i = 46 ∨ i = 73 := by
  decide +kernel

private theorem critical_candidates : ∀ i : Fin 120,
    (∀ j, j ≠ 0 → 0 ≤ (![0,0,0,0,0,0,0,1] : Fin 8 → ℤ) j + eps i j) →
      i = 0 ∨ i = 1 ∨ i = 23 ∨ i = 27 ∨ i = 59 ∨ i = 9 ∨ i = 46 := by
  decide +kernel

private theorem critical_requires : ∀ i : Fin 120,
    (i = 27 ∨ i = 59 ∨ i = 9 ∨ i = 46) → eps i 0 = -1 := by
  decide +kernel

theorem not_new (a : L) (i : Fin 120) (hi : 9 < i.val) (hne : i ≠ 23) :
    i ∉ newIndices a := by
  intro h
  have := newIndices_bound a i h
  omega

namespace Before
variable {a : Weight E₈ k} (b : Before hk a)
include b

theorem fork_support (ha : a.val = ![1,1,0,0,0,0,0,0]) (r : Row hk a)
    (x : W) (hx : r.diff x ≠ 0) :
    (x = closedLabel a ∧ E₈.level a.val = k) ∨
    ∃ i : Fin 120, (i = 0 ∨ i = 6 ∨ i = 9 ∨ i = 10 ∨ i = 77) ∧ x.degree = a.degree + eps i := by
  by_cases hn : x = closedLabel a
  · left
    refine ⟨hn,a.property.eq_or_lt.resolve_right fun hl => hx ?_⟩
    rw [hn]
    apply b.diagonal_pair hk r hl 0 1 (by decide)
    · rw [ha]; decide
    · rw [ha]; decide
    · rw [ha]; decide +kernel
    · rw [ha]; decide +kernel
    · rw [ha]; decide +kernel
  obtain ⟨i,he⟩ := b.positive hk r x hx hn
  right
  refine ⟨i,?_,he⟩
  have h := fork_candidates i fun j => by
    have hj : (x.val j : ℤ) = (a.val j : ℤ) + eps i j := congrFun he j
    rw [ha] at hj
    fin_cases j <;> simp at hj ⊢ <;> omega
  rcases h with h|h|h|h|h|rfl|rfl|rfl
  all_goals try omega
  · exfalso
    apply hx
    refine b.transfer hk r x 24 he (not_new a _ (by decide) (by decide))
      ![0,1,0,0,0,0,0,0] ![0,0,0,0,0,1,0,0] ?_ ?_ ?_ ?_
    · rw [ha]; decide +kernel
    · rw [ha]; decide +kernel
    · rw [ha]; decide +kernel
    · decide +kernel
  · exfalso
    apply hx
    refine b.transfer hk r x 46 he (not_new a _ (by decide) (by decide))
      ![1,0,0,0,0,0,0,0] ![0,0,0,0,0,0,1,0] ?_ ?_ ?_ ?_
    · rw [ha]; decide +kernel
    · rw [ha]; decide +kernel
    · rw [ha]; decide +kernel
    · decide +kernel
  · exfalso
    apply hx
    refine b.transfer hk r x 73 he (not_new a _ (by decide) (by decide))
      ![0,1,0,0,0,0,0,0] ![1,0,0,0,0,0,0,1] ?_ ?_ ?_ ?_
    · rw [ha]; decide +kernel
    · rw [ha]; decide +kernel
    · rw [ha]; decide +kernel
    · decide +kernel

theorem critical_support (n : ℕ) (ha : a.val = ![n,0,0,0,0,0,0,1]) (r : Row hk a)
    (x : W) (hx : r.diff x ≠ 0) :
    (x = closedLabel a ∧ E₈.level a.val = k) ∨
    ∃ i : Fin 120, (i = 0 ∨ i = 1 ∨ i = 23 ∨ (n = 1 ∧ (i = 27 ∨ i = 59))) ∧
      x.degree = a.degree + eps i := by
  by_cases hn : x = closedLabel a
  · left
    refine ⟨hn,a.property.eq_or_lt.resolve_right fun hl => hx ?_⟩
    rw [hn]
    rcases Nat.eq_zero_or_pos n with rfl|hp
    · exact b.diagonal_adjoint hk r hl ha
    apply b.diagonal_pair hk r hl 0 7 (by decide)
    · simpa [ha] using hp
    · simp [ha]
    · intro u h₁ h₂
      rw [ha]
      fin_cases u <;> simp at *
    · rw [ha,level_eq,level_eq];simp;omega
    · rw [ha,level_eq,level_eq];simp;omega
  obtain ⟨i,he⟩ := b.positive hk r x hx hn
  right
  refine ⟨i,?_,he⟩
  have h := critical_candidates i fun j hj => by
    have e : (x.val j : ℤ) = (a.val j : ℤ) + eps i j := congrFun he j
    rw [ha] at e
    fin_cases j <;> simp at hj e ⊢ <;> omega
  rcases h with h|h|h|h
  · exact Or.inl h
  · exact Or.inr (Or.inl h)
  · exact Or.inr (Or.inr (Or.inl h))
  have e : (x.val 0 : ℤ) = (a.val 0 : ℤ) + eps i 0 := congrFun he 0
  rw [ha,critical_requires i h] at e
  simp only [Matrix.cons_val_zero] at e
  have hp : 0 < n := by omega
  rcases h with h|h|h|h
  · by_cases h' : n = 1
    · exact Or.inr (Or.inr (Or.inr ⟨h',Or.inl h⟩))
    subst i
    exfalso
    apply hx
    refine b.transfer hk r x 27 he (not_new a _ (by decide) (by decide))
      ![1,0,0,0,0,0,0,1] ![0,0,1,0,0,0,0,0] ?_ ?_ ?_ ?_
    · rw [ha];intro j;fin_cases j <;> simp
      omega
    · rw [ha,level_eq,level_eq];simp;omega
    · rw [ha,level_eq,level_eq];simp;omega
    · decide +kernel
  · by_cases h' : n = 1
    · exact Or.inr (Or.inr (Or.inr ⟨h',Or.inr h⟩))
    subst i
    exfalso
    apply hx
    refine b.transfer hk r x 59 he (not_new a _ (by decide) (by decide))
      ![1,0,0,0,0,0,0,1] ![0,0,0,0,0,1,0,0] ?_ ?_ ?_ ?_
    · rw [ha];intro j;fin_cases j <;> simp
      omega
    · rw [ha,level_eq,level_eq];simp;omega
    · rw [ha,level_eq,level_eq];simp;omega
    · decide +kernel
  · subst i
    obtain ⟨w,hw⟩ := nine_occurs hk a x he
    have hn' : (9 : Fin 120) ∉ newIndices a := by
      rw [mem_newIndices,ha]
      simp
    exact (hx (r.edge_zero (b.accurate hk) x (b.known hk x 9 he hn') (true,9) he
      (r.label_of_highest x hw))).elim
  subst i
  exfalso
  apply hx
  refine b.transfer hk r x 46 he (not_new a _ (by decide) (by decide))
    ![1,0,0,0,0,0,0,0] ![0,0,0,0,0,0,1,0] ?_ ?_ ?_ ?_
  · rw [ha];intro j;fin_cases j <;> simp
    omega
  · rw [ha,level_eq,level_eq];simp;omega
  · rw [ha,level_eq,level_eq];simp;omega
  · decide +kernel

end Before

end CatLib.WZW.TypeE8
