/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 06:16:51 +08:00
-/
module

public import CatLib.Algebra.BoolSign
public import CatLib.NumberTheory.QuadraticEmbeddings
public import Mathlib.Logic.Equiv.Bool
public import Mathlib.NumberTheory.DirichletCharacter.Basic
public import Mathlib.Tactic

/-! # Fourier coefficients on a pair of quadratic embeddings

Extracted from the rank-four estimates of Ce Shen in
`Classification.RankFour.QuadraticModularCharacters` and
`Classification.RankFour.ConductorBounds`. The same action and comparison
with a smaller conductor apply to the quadratic case in any rank.
-/

@[expose] public section
noncomputable section
namespace CatLib.QuadraticCharacter
open IntermediateField
set_option backward.isDefEq.respectTransparency false

/-- The identity and the nontrivial quadratic action. -/
def embeddings (τ : ℂ ≃+* ℂ) (b : Bool) := if b then τ else RingEquiv.refl ℂ

theorem weight_norm (b) : ‖BoolSign.signScalar b‖ = 1 := by cases b <;> simp [BoolSign.signScalar]

variable {K : IntermediateField ℚ ℂ} {τ : ℂ ≃+* ℂ}

theorem embeddings_injective {x : ℂ} (mem : x ∈ K) (move : τ x ≠ x) :
    Function.Injective (fun b => (embeddings τ b).toRatAlgEquiv.toAlgHom.comp K.val) := by
  intro i j h
  have eq : embeddings τ i x = embeddings τ j x := DFunLike.congr_fun h ⟨x,mem⟩
  cases i <;> cases j
  · rfl
  · exact (move eq.symm).elim
  · exact (move eq).elim
  · rfl

/-- Both the signs and the algebraic action are transported by the
identity or by the transposition, according to the Dirichlet character. -/
theorem orbit_of_sign [FiniteDimensional ℚ K]
    (pair : ∀ x : K, ((Algebra.trace ℚ K x:ℚ):ℂ) = (x:ℂ)+τ x ∧
      ((Algebra.norm ℚ x:ℚ):ℂ) = (x:ℂ)*τ x)
    {σ : ℂ ≃+* ℂ} {a : ℂ}
    (act : (a = 1 ∧ ∀ z ∈ K, σ z = z) ∨ (a = -1 ∧ ∀ z ∈ K, σ z = τ z)) :
    ∃ π : Equiv.Perm Bool, (∀ b, BoolSign.signScalar b = a * BoolSign.signScalar (π b)) ∧
      ∀ (b : Bool) (z : ℂ), z ∈ K → σ (embeddings τ b z) = embeddings τ (π b) z := by
  rcases act with ⟨v,h⟩|⟨v,h⟩
  · refine ⟨Equiv.refl _,fun b => by simp [v],fun b z mem => ?_⟩
    cases b
    · exact h _ mem
    · exact h _ (trace_conjugate pair mem).1
  · refine ⟨Equiv.boolNot,fun b => by cases b <;> simp [BoolSign.signScalar,v,Equiv.boolNot],fun b z mem => ?_⟩
    cases b
    · exact h _ mem
    · exact (h _ (trace_conjugate pair mem).1).trans (trace_conjugate pair mem).2

theorem norm_inv_sum (τ : ℂ ≃+* ℂ) (z : ℂ) :
    ‖∑ b, BoolSign.signScalar b * (embeddings τ b z)⁻¹‖^2 = ‖z⁻¹ - (τ z)⁻¹‖^2 := by
  rw [Fintype.sum_bool]
  simp [embeddings,BoolSign.signScalar,sub_eq_neg_add]

/-- Decreasing the conductor under divisibility weakens the reciprocal
conductor bound, including its common-factor correction. -/
theorem gcd_div_le_of_dvd (n : ℕ) {a b : ℕ} (pos : 0 < b) (dvd : a ∣ b) :
    (b.gcd n:ℝ) / b ≤ (a.gcd n:ℝ) / a := by
  obtain ⟨k,rfl⟩ := dvd
  have ap := Nat.pos_of_mul_pos_right pos
  have kp := Nat.pos_of_mul_pos_left pos
  have gd : (a*k).gcd n ∣ a.gcd n * k := by
    rw [← Nat.gcd_mul_right]
    exact Nat.dvd_gcd (Nat.gcd_dvd_left ..) ((Nat.gcd_dvd_right ..).trans (dvd_mul_right n k))
  have gp : 0 < a.gcd n * k := Nat.mul_pos (Nat.gcd_pos_of_pos_left _ ap) kp
  have le : ((a*k).gcd n:ℝ) ≤ (a.gcd n:ℝ)*k := by exact_mod_cast Nat.le_of_dvd gp gd
  have bp : (0:ℝ) < (a:ℝ)*k := by exact_mod_cast pos
  have ar : (0:ℝ) < a := by exact_mod_cast ap
  rw [Nat.cast_mul]
  apply (div_le_div_iff₀ bp ar).mpr
  calc
    _ ≤ ((a.gcd n:ℝ)*k)*a := mul_le_mul_of_nonneg_right le ar.le
    _ = _ := by ring

end CatLib.QuadraticCharacter
