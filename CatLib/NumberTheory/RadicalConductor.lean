/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-24 04:53:40 +08:00
-/
module

public import CatLib.NumberTheory.QuadraticCharacterConductor
public import CatLib.NumberTheory.QuadraticCyclotomicCharacter

/-! # Detecting the fundamental discriminant from one cyclotomic radical -/

@[expose] public section
noncomputable section
namespace CatLib.QuadraticCharacter
open IntermediateField Polynomial
open scoped IntermediateField

private theorem degree_two {m : ℕ} {x : ℂ} (sq : x^2=m) (τ : ℂ ≃ₐ[ℚ] ℂ) (moves : τ x ≠ x) :
    Module.finrank ℚ ℚ⟮x⟯ = 2 := by
  have mon : (X^2-C (m:ℚ)).Monic := monic_X_pow_sub_C _ (by decide)
  have root : aeval x (X^2-C (m:ℚ)) = 0 := by simp [sq]
  have int : IsIntegral ℚ x := ⟨_,mon,root⟩
  have le : Module.finrank ℚ ℚ⟮x⟯ ≤ 2 := by
    rw [adjoin.finrank int]
    exact (natDegree_le_natDegree (minpoly.min ℚ x mon root)).trans_eq
      (natDegree_X_pow_sub_C ..)
  have pos := (adjoin.finrank int).symm ▸ minpoly.natDegree_pos int
  by_contra ne
  have one : Module.finrank ℚ ℚ⟮x⟯ = 1 := by omega
  obtain ⟨a,ha⟩ := (finrank_adjoin_simple_eq_one_iff.mp one : x ∈ (⊥ : IntermediateField ℚ ℂ))
  exact moves (by rw [←ha]; exact τ.commutes a)

theorem radical_conductor {N m : ℕ} [NeZero N] {x : ℂ} {s : ℤ}
    (sf : Squarefree m) (sq : x^2=m*(s:ℂ)^2) (nz : x ≠ 0)
    (mem : x ∈ ℚ⟮ZMod.stdAddChar (1:ZMod N)⟯)
    (τ : ℂ ≃ₐ[ℚ] ℂ) (flip : τ x = -x)
    (γ : (ZMod N)ˣ → ℂ ≃+* ℂ)
    (power : ∀ u, γ u (ZMod.stdAddChar (1:ZMod N)) =
      ZMod.stdAddChar (1:ZMod N)^(u:ZMod N).val) :
    ∃ χ : DirichletCharacter ℂ N, χ.IsQuadratic ∧ χ.Even ∧
      fundamentalDiscriminant m ∣ χ.conductor ∧
      ∀ u : (ZMod N)ˣ, γ u x = χ u * x := by
  let K := ℚ⟮ZMod.stdAddChar (1:ZMod N)⟯
  let y := (Real.sqrt m : ℂ)
  have square : y^2=(m:ℂ) := by dsimp [y]; exact_mod_cast Real.sq_sqrt (Nat.cast_nonneg m : (0:ℝ)≤m)
  obtain ⟨t,e⟩ : ∃ t : ℤ, x = y * (t : ℂ) := by
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp (sq.trans (by rw [mul_pow,square] : _=(y*s)^2)) with a|a
    · exact ⟨s,a⟩
    exact ⟨-s,by rw [Int.cast_neg,mul_neg,a]⟩
  have tn := (mul_ne_zero_iff.mp (e.symm.trans_ne nz)).2
  have ym : y ∈ K := by
    rw [show y = x / t from (eq_div_iff tn).mpr e.symm]
    exact K.div_mem mem (K.intCast_mem t)
  have neg : τ y = -y := by
    rw [e,map_mul,map_intCast,← neg_mul] at flip
    exact mul_right_cancel₀ tn flip
  have diff : τ y ≠ y := by
    intro q
    apply nz
    rw [e,show y = 0 by linear_combination (neg-q)/2,zero_mul]
  obtain ⟨χ,quad,even,act,full⟩ := quadratic_character_of_cyclotomic
    (degree_two square τ diff) (Nat.pos_of_ne_zero sf.ne_zero) (mem_adjoin_simple_self ℚ y)
    τ neg (adjoin_simple_le_iff.mpr ym) γ power
  obtain ⟨k,eq⟩ := conductor_eq_fundamentalDiscriminant_mul_sq sf χ quad even full
  refine ⟨χ,quad,even,?_,fun u => ?_⟩
  · exact_mod_cast (show (fundamentalDiscriminant m : ℤ) ∣ χ.conductor from ⟨k^2,eq⟩)
  rw [e,map_mul,map_intCast]
  rcases act u with ⟨a,b⟩|⟨a,b⟩
  · rw [a,b y (mem_adjoin_simple_self ℚ y),one_mul]
  rw [a,b y (mem_adjoin_simple_self ℚ y),neg,neg_mul,neg_one_mul]

end CatLib.QuadraticCharacter
