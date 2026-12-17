/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-14 21:22:00 +08:00
-/
module

public import CatLib.Modular.WZW.TypeFEdge
public import CatLib.Modular.WZW.TypeFSpecial

/-! # Separating two upper shifts of an F₄ vector product

The remaining multiplicities have one sign. The separating arc starts
at a chosen upward step and ends at the highest short root.
-/

@[expose] public section
noncomputable section
namespace CatLib.WZW.TypeF
open DynkinType CategoryTheory MonoidalCategory Limits
open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 850000
attribute [local instance] Abelian.hasFiniteBiproducts
variable {k : ℕ} (hk : 1 ≤ k)
local notation "V" => vector hk
local notation "L" => Weight F₄ k
local notation "W" => Weight F₄ (k+1)
local notation "N" => 2*F₄.shiftedLevel k

def ratio (a : L) (x : W) := closedTwist k x / a.twist

def Ends (a : L) (j : Fin 12) (x : W) : Prop :=
  ∃ i, (i = 0 ∨ i = j) ∧ x.degree = a.degree + eps i

def Outside (a : L) (j : Fin 12) (x : W) : Prop :=
  OutsideArc (v k) (N) (position a.val j + 1) (position a.val 0 + 1) (ratio a x)

def Allowed (a : L) (j : Fin 12) (x : W) (z : ℂ) : Prop :=
  Ends a j x ∨ Outside a j x ∧ RealNonpos z

theorem ratio_self (a : L) : ratio a (closedLabel a) = 1 := div_self a.twist_ne_zero

theorem ratio_step (a : L) (x : W) (i : Fin 12) (h : x.degree = a.degree + eps i) :
    ratio a x = v k * letter k a.val i := by
  rw [ratio,twist_shift k a x i h,mul_div_cancel_left₀ _ a.twist_ne_zero]

theorem ratio_pow (a : L) (x : W) (i : Fin 12) (h : x.degree = a.degree + eps i) :
    ratio a x = v k ^ (position a.val i + 1) := by
  rw [ratio_step a x i h,letter_eq,pow_succ']

theorem outside_self (a : L) (j : Fin 12) : Outside a j (closedLabel a) :=
  ⟨0,by have := F₄.shiftedLevel_pos k; omega, Or.inl (Nat.succ_pos _),
    (ratio_self a).trans (pow_zero _).symm⟩

theorem outside_step (a : L) (j : Fin 12) (x : W) (i : Fin 12)
    (h : x.degree = a.degree + eps i) (hi : position a.val i < position a.val j) :
    Outside a j x :=
  ⟨_,(position_bounds k a i).2, Or.inl (Nat.succ_lt_succ hi),ratio_pow a x i h⟩

theorem outside_nine (a : L) (ha : special a) (c : L)
    (h : a.degree = c.degree + eps 9) : Outside a 3 (closedLabel c) := by
  have hc := position_shift c.val a.val 9 h 9
  rw [eps_length] at hc
  have b : position a.val 0 + 1 < (N) + 1 - position a.val 9 := by
    have hl := a.property
    rw [level_eq] at hl
    unfold special at ha
    simp [position,simpleCoeff,shiftedLevel]
    omega
  have := position_bounds k a 9
  refine ⟨(N) + 1 - position a.val 9,by omega,Or.inr (by omega),?_⟩
  have e := ratio_pow c (closedLabel a) 9 h
  rw [ratio, closedTwist_closedLabel] at e ⊢
  apply mul_left_cancel₀ (div_ne_zero a.twist_ne_zero c.twist_ne_zero)
  rw [div_mul_div_cancel₀ c.twist_ne_zero,div_self a.twist_ne_zero,e,← pow_add,
    show position c.val 9 + 1 + ((N) + 1 - position a.val 9) = (N) by omega]
  exact (v_primitive k).pow_eq_one.symm

theorem arc_row (a : L) (j : Fin 12) (hj : F₄.signedLevel (eps j) = 1)
    {m : ℕ} (f : Fin m → W)
    (e : a.integrableModule ⊗ (V).integrableModule ≅ ⨁ fun i => (f i).closedModule hk)
    (hs : ∀ x, probeDifference hk a (V) f x ≠ 0 →
      Allowed a j x (probeDifference hk a (V) f x)) (x : W) :
    probeDifference hk a (V) f x = 0 := by
  have ht := closed_balancing hk a (V) f e
  obtain ⟨hr,hi⟩ := twist_tests hk a (V) f (vector_character hk) ht
  have ho := probeDifference_sum hk a (V) f e (vector_character hk) (F₄.one_mem_probeSpace k)
  have h₀ : F₄.signedLevel (eps 0) = 1 := by rw [eps_level]; rfl
  have le : position a.val j ≤ position a.val 0 := by
    rcases eq_or_ne j 0 with rfl|ne
    · exact le_rfl
    exact (position_lt a.val (Fin.pos_of_ne_zero ne) h₀ hj).le
  refine tests_arc (probeDifference hk a (V) f) (ratio a)
    (m := (N)) (q := v k) rfl
    (Nat.succ_le_succ le) (position_bounds k a 0).2 ho hr hi (Ends a j) ?_ ?_ hs x
  · rintro y ⟨i,rfl|rfl,h⟩
    · exact Or.inr (ratio_pow a y _ h)
    exact Or.inl (ratio_pow a y _ h)
  rintro y z ⟨i,ei,hy⟩ ⟨l,el,hz⟩ eq
  rw [ratio_step a y i hy,ratio_step a z l hz] at eq
  have hm (p : Fin 12) (hp : p = 0 ∨ p = j) : F₄.signedLevel (eps p) = 1 := by
    rcases hp with rfl|rfl <;> assumption
  obtain rfl := letter_injOn k a (hm i ei) (hm l el) (mul_left_cancel₀ (v_ne_zero k) eq)
  exact Weight.degree_injective (hy.trans hz.symm)

end CatLib.WZW.TypeF
