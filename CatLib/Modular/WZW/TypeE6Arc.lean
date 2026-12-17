/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-14 21:46:38 +08:00
-/
module

public import CatLib.Modular.WZW.TypeE6Edge
public import CatLib.Modular.WZW.TypeE6Position

/-! # A separating arc for each signed E₆ minuscule row

Normalize the twist by its value at the top shift. The two remaining
unknowns lie at the endpoints of a short arc. The constant and two
opposite twist tests then detect every difference in the row.
-/

@[expose] public section
noncomputable section
namespace CatLib.WZW.TypeE6
open DynkinType CategoryTheory MonoidalCategory Limits
open scoped Classical
attribute [local instance] Abelian.hasFiniteBiproducts
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000
variable {k : ℕ} (hk : 1 ≤ k) (s : Bool)
local notation "V" => vector hk s
local notation "L" => Weight E₆ k
local notation "W" => Weight E₆ (k+1)
local notation "N" => 3 * E₆.shiftedLevel k

def ratio (a : L) (x : W) : ℂ :=
  a.twist * (v k ^ 2 * phase k a.val s (topIndex s)) / closedTwist k x

def Ends (a : L) (x : W) : Prop :=
  ∃ i, i ∈ newIndices a s ∧ x.degree = a.degree + step (s,i)

def Outside (a : L) (x : W) : Prop :=
  OutsideArc (v k) (N) 0 (gap a s (lastIndex a s)).toNat (ratio s a x)

theorem ratio_step (a : L) (x : W) (i : Fin 27) (h : x.degree = a.degree + step (s,i)) :
    ratio s a x = v k ^ (gap a s i).toNat := by
  rw [ratio,twist_shift k a x s i h,mul_div_mul_left _ _ a.twist_ne_zero,
    mul_div_mul_left _ _ (pow_ne_zero _ (v_ne_zero k)),phase_eq,phase_eq,
    ← zpow_natCast,Int.toNat_of_nonneg (gap_nonneg a s i),gap,zpow_sub₀ (v_ne_zero k)]

theorem outside_step (a : L) (x : W) (i : Fin 27) (h : x.degree = a.degree + step (s,i))
    (h₁ : gap a s (lastIndex a s) < gap a s i)
    (h₂ : gap a s i < 3 * (E₆.shiftedLevel k : ℤ)) : Outside s a x := by
  have := gap_nonneg a s (lastIndex a s)
  exact ⟨_,by omega,Or.inr (by omega),ratio_step s a x i h⟩

private theorem gap_injective (a : L) {i j : Fin 27} (hi : i ∈ newIndices a s)
    (hj : j ∈ newIndices a s) (h : v k ^ (gap a s i).toNat = v k ^ (gap a s j).toNat) :
    i = j := by
  have hl (i) (hi : i ∈ newIndices a s) : (gap a s i).toNat < (N) := by
    rcases (mem_newIndices _ _ _).mp hi with rfl|rfl
    · rw [gap_top]
      have := E₆.shiftedLevel_pos k
      omega
    have := gap_last_lt a s
    have := E₆.shiftedLevel_pos k
    omega
  have e := (v_primitive k).pow_inj (hl i hi) (hl j hj) h
  have pos (i : Fin 27) (h : (gap a s i).toNat = 0) : i = topIndex s := by
    by_contra hn
    have := gap_pos a s i hn
    omega
  rcases (mem_newIndices _ _ _).mp hi with rfl|rfl
  · exact (pos j (by rw [← e,gap_top];rfl)).symm
  rcases (mem_newIndices _ _ _).mp hj with rfl|rfl
  · exact pos _ (by rw [e,gap_top];rfl)
  rfl

theorem arc_row (a : L) {m : ℕ} (f : Fin m → W)
    (e : a.integrableModule ⊗ (V).integrableModule ≅ ⨁ fun i => (f i).closedModule hk)
    (hs : ∀ x, probeDifference hk a (V) f x ≠ 0 →
      Ends s a x ∨ Outside s a x ∧ RealNonpos (probeDifference hk a (V) f x)) :
    ∀ x, probeDifference hk a (V) f x = 0 := by
  let D := probeDifference hk a (V) f
  obtain ⟨hr,hi⟩ := twist_tests hk a (V) f (vector_character hk s)
    (closed_balancing hk a (V) f e)
  have h₁ : ratio s a ∈ tests D := by
    convert (tests _).smul_mem (v k ^ 2 * phase k a.val s (topIndex s)) hi using 1
    ext x
    simp only [ratio,Pi.smul_apply,smul_eq_mul,inv_div]
    ring
  have h₂ : (fun x => (ratio s a x)⁻¹) ∈ tests D := by
    convert (tests _).smul_mem (v k ^ 2 * phase k a.val s (topIndex s))⁻¹ hr using 1
    ext x
    simp only [ratio,Pi.smul_apply,smul_eq_mul,inv_inv,div_eq_mul_inv,mul_inv_rev]
    ring
  have ho := probeDifference_sum hk a (V) f e (vector_character hk s) (E₆.one_mem_probeSpace k)
  have bound := gap_last_lt a s
  have := E₆.shiftedLevel_pos k
  refine tests_arc D (ratio s a) (m := (N)) (q := v k) (i := 0)
    (j := (gap a s (lastIndex a s)).toNat) rfl (Nat.zero_le _) (by omega)
    ho h₁ h₂ (Ends s a) ?_ ?_ hs
  · rintro x ⟨i,hi,h⟩
    rw [ratio_step s a x i h]
    rcases (mem_newIndices _ _ _).mp hi with rfl|rfl
    · rw [gap_top]; exact Or.inl rfl
    exact Or.inr rfl
  rintro x y ⟨i,hi,hx⟩ ⟨j,hj,hy⟩ eq
  rw [ratio_step s a x i hx,ratio_step s a y j hy] at eq
  obtain rfl := gap_injective s a hi hj eq
  exact Weight.degree_injective (hx.trans hy.symm)

end CatLib.WZW.TypeE6
