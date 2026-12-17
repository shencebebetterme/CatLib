/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-14 14:29:48 +08:00
-/
module

public import CatLib.FusionCategory.Frobenius.LocalInternalEnd

/-! # Comparing normalizations on one component

All the numerical identities in Proposition 10.1 and §10.3 follow together
from proportionality of dimension functions, two internal-end dimensions,
and the strict dimension estimate for a proper subobject.
-/

@[expose] public section
noncomputable section
namespace CatLib.Frobenius.Local
open CategoryTheory Limits MonoidalCategory MonoidalLeftAction FusionCenter
open scoped MonoidalLeftAction Classical
attribute [local instance] Abelian.hasFiniteBiproducts
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 850000
set_option synthInstance.maxSize 4096


variable {N : Type*} [Category* N] [Abelian N] [Fintype (SimpleClass N)]

/-- The sum of squares using the old normalization, restricted to the new simple labels. -/
def mass (m : N → ℝ) : ℝ := ∑ i : SimpleClass N, m i.rep ^ 2

/-- The two normalized vectors are m (ambient) and t (intrinsic).
D is the acting dimension, A and B the dimensions of the old and new
internal ends. P expresses containment of the generated subcategory. -/
structure Comparison (m t : N → ℝ) (J : N) (D A B : ℝ) (P : Prop) : Prop where
  ratio (K : N) [Simple K] : t K ^ 2 / m K ^ 2 = D / mass m
  projected : D / mass m = B / A
  positive : 0 < B / A
  bound : B / A ≤ 1
  at_base : P ↔ t J = m J
  mass_eq : P ↔ mass m = D
  all_simples : P ↔ ∀ K : N, [Simple K] → t K = m K
  mass_formula : mass m = D * A / B
  mass_ge : D ≤ mass m
  dimension (K : N) : t K = Real.sqrt (D / mass m) * m K

theorem compare [Nonempty (SimpleClass N)] (m t : N → ℝ) (J : N) [Simple J]
    {D A B : ℝ} {P : Prop}
    (pos : ∀ K, [Simple K] → 0 < m K)
    (scale : ∃ c : ℝ, 0 < c ∧ ∀ K, t K = c * m K)
    (n : mass t = D) (a : A = m J ^ 2) (b : B = t J ^ 2) (le : B ≤ A) (eq : B = A ↔ P) :
    Comparison m t J D A B P := by
  obtain ⟨c,hc,h⟩ := scale
  have hm : 0 < mass m := Finset.sum_pos (fun i _ => sq_pos_of_pos (pos i.rep)) Finset.univ_nonempty
  have ha : 0 < A := by rw [a]; exact sq_pos_of_pos (pos J)
  have sq : B = c ^ 2 * A := by rw [a,b,h,mul_pow]
  have hb : 0 < B := sq.symm ▸ mul_pos (sq_pos_of_pos hc) ha
  have hd : D = c ^ 2 * mass m := by
    rw [← n,mass,mass]
    simp_rw [h,mul_pow,Finset.mul_sum]
  have r : D / mass m = c ^ 2 := (div_eq_iff hm.ne').mpr hd
  have r' : B / A = c ^ 2 := (div_eq_iff ha.ne').mpr sq
  have iff₁ : P ↔ c ^ 2 = 1 := by
    rw [← eq, sq, mul_eq_right₀ ha.ne']
  have iff₂ : P ↔ c = 1 := iff₁.trans ⟨fun h => by nlinarith,fun h => by rw [h,one_pow]⟩
  have atJ : P ↔ t J = m J := by rw [iff₂,h,mul_eq_right₀ (pos J).ne']
  refine ⟨?_,r.trans r'.symm,div_pos hb ha,(div_le_one ha).mpr le,atJ,?_,?_,?_,?_,?_⟩
  · intro K _
    rw [r,h,mul_pow,mul_div_cancel_right₀ _ (sq_pos_of_pos (pos K)).ne']
  · rw [iff₁,← r, div_eq_one_iff_eq hm.ne', eq_comm]
  · exact ⟨fun hp K _ => by rw [h,iff₂.mp hp,one_mul], fun ht => atJ.mpr (ht J)⟩
  · apply (eq_div_iff hb.ne').mpr
    rw [sq,hd]
    ring
  · exact (div_le_one hm).mp (by rw [r,← r']; exact (div_le_one ha).mpr le)
  · intro K
    rw [r,Real.sqrt_sq hc.le,h]

end CatLib.Frobenius.Local
