/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-14 22:16:43 +08:00
-/
module

public import CatLib.Modular.WZW.TypeE8Endpoints

/-! # The three remaining shifts on the E₈ critical ray

The exponents relative to the leading shift are exactly 0, 2 and 14,
independently of the initial coordinate. The same first exponent
also covers the diagonal when the leading shift folds.
-/

@[expose] public section
noncomputable section
namespace CatLib.WZW.TypeE8
open DynkinType
open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000
set_option maxRecDepth 4096
variable {k : ℕ}
local notation "L" => Weight E₈ k
local notation "W" => Weight E₈ (k+1)

theorem three_zero (hk : 2 ≤ k) (a : L) (r : Row hk a) (n : ℕ)
    (ha : a.val = ![n,0,0,0,0,0,0,1])
    (hs : ∀ x, r.diff x ≠ 0 → (x = closedLabel a ∧ E₈.level a.val = k) ∨
      ∃ i : Fin 120, (i = 0 ∨ i = 1 ∨ i = 23) ∧ x.degree = a.degree + eps i)
    (x : W) : r.diff x = 0 := by
  have h : 14 < E₈.shiftedLevel k := by
    rw [shiftedLevel,dualCoxeter_E₈]
    omega
  have h₁ := (v_primitive k).pow_ne_one_of_pos_of_lt (l := 2) (by decide) (by omega)
  have h₂ := (v_primitive k).pow_ne_one_of_pos_of_lt (l := 14) (by decide) h
  have h₃ : v k ^ 2 ≠ v k ^ 14 :=
    fun e => (show (2 : ℕ) ≠ 14 by decide) ((v_primitive k).pow_inj (by omega) h e)
  have one : gap a 1 = 2 := by norm_num [ha,gap,position,rootPair,simpleCoeff]
  have last : gap a 23 = 14 := by norm_num [ha,gap,position,rootPair,simpleCoeff]; ring
  have zero : gap a 0 = 0 := sub_self _
  have supp (w : W) (hw : r.diff w ≠ 0) :
      ∃ i, (i = 0 ∨ i = 1 ∨ i = 23) ∧ Main a i w := by
    rcases hs w hw with ⟨rfl,e⟩ | ⟨i,hi,he⟩
    · exact ⟨0,Or.inl rfl,by rw [Main,ite_eq_left rfl]; exact Or.inr ⟨e,rfl⟩⟩
    refine ⟨i,hi,?_⟩
    unfold Main
    split
    · subst i
      exact Or.inl he
    exact he
  obtain ⟨ho,hr,hi,_⟩ := r.row_tests
  refine tests_three r.diff ho hr hi h₁ h₂ h₃ ?_ ?_ x
  · intro z hz
    obtain ⟨i,hj,he⟩ := supp z hz
    rw [he.ratio_eq]
    refine ⟨pow_ne_zero _ (v_ne_zero _),?_⟩
    rcases hj with rfl|rfl|rfl <;> simp [zero,one,last]
  intro z w hz hw e
  obtain ⟨i,hti,ei⟩ := supp z hz
  obtain ⟨j,htj,ej⟩ := supp w hw
  rw [ei.ratio_eq,ej.ratio_eq] at e
  have hb (m : Fin 120) : (gap a m).toNat < E₈.shiftedLevel k := by
    have := gap_lt a m
    omega
  have he := (v_primitive k).pow_inj (hb i) (hb j) e
  have hij : i = j := by rcases hti with rfl|rfl|rfl <;> rcases htj with rfl|rfl|rfl <;> omega
  subst j
  exact ei.unique ej

end CatLib.WZW.TypeE8
