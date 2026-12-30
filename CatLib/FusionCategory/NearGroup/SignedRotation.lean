/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 07:06:05 +08:00
-/
module

public import CatLib.FusionCategory.NearGroup.VacuumTrace
public import CatLib.LinearAlgebra.FiniteOrderTrace

/-! # Extremal trace of the third power of rotation -/

@[expose] public section
noncomputable section
namespace CatLib.FusionMultiplicity.NearGroup
open CategoryTheory
open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 950000

variable {I M G : Type} [Fintype I] [DecidableEq I] [Fintype M] [DecidableEq M]
  [AddCommGroup G] {N : Rules I M} (S : NearGroup N G) (R : N.Recoupling ℂ)
set_option quotPrecheck false
local notation "ℓ" => S.line
local notation "X" => S.star
local notation "u" => N.unitSlot

open Matrix
local notation "J" => S.rotation R 0
local notation "V" => S.cup R 0
local notation "W" => S.cap R 0
local notation "t" => S.cross R 0 0

variable [Fintype G] {S R} (h : S.Normal R) (vac : S.cross R 0 0 ≠ 0)
  {ε : ℂ} (sign : ε ^ 2 = 1)
  (mass : (Fintype.card G : ℂ) * S.cross R 0 0 ^ 2 +
    ε * (Fintype.card M : ℂ) * S.cross R 0 0 = 1)
include h vac sign mass

/-- The trace reaches the extreme value determined by the sign of
the self-pairing. Hence three rotations act by that same sign. -/
theorem Normal.rotation_cube : J ^ 3 = ε • (1 : Matrix M M ℂ) := by
  have ht : (J ^ 3).trace = ε * Fintype.card M := by
    apply mul_left_cancel₀ vac
    linear_combination h.trace_cube vac - mass
  let T := ε • J ^ 3
  have sqr : T ^ 2 = 1 := by
    unfold T
    rw [smul_pow,sign,one_smul,← pow_mul,S.rotation_six R vac]
  have tr : T.trace = Fintype.card M := by
    unfold T
    rw [trace_smul,ht,smul_eq_mul,← mul_assoc,← sq,sign,one_mul]
  have eq : T = 1 := by
    apply Matrix.toLin'.injective
    rw [Matrix.toLin'_one]
    apply Module.End.eq_one_of_pow_eq_one_of_trace_eq_finrank (N := 2) (by decide)
    · rw [← Matrix.toLin'_pow,sqr,Matrix.toLin'_one]
      rfl
    · rw [Matrix.trace_toLin'_eq,tr,Module.finrank_pi]
  rw [← eq,show T = _ from rfl,smul_smul,← sq,sign,one_smul]

theorem Normal.cup_symmetry : Vᵀ = ε • V := by
  rw [S.cup_transpose R vac,h.rotation_cube vac sign mass,Matrix.mul_smul,mul_one]

theorem Normal.translated_trace (a : G) :
    (S.cup R a * J * Wᵀ).trace = ε * t * (S.left R (-a)).trace := by
  have c : S.cup R a = V * S.left R (-a) := by
    rw [← h.cup_left a,mul_assoc,← h.left_add,add_neg_cancel,S.left_zero,mul_one]
  have q : V * W * Jᵀ = t • (1 : Matrix M M ℂ) := by
    rw [mul_assoc,← S.rotation_cap R vac,← mul_assoc,S.cup_rotation_cap R vac]
  rw [c,← trace_transpose,transpose_mul,transpose_transpose,transpose_mul,transpose_mul,
    h.cup_symmetry vac sign mass,← mul_assoc,← mul_assoc,trace_mul_cycle,
    ← mul_assoc,Matrix.smul_mul,Matrix.smul_mul,Matrix.smul_mul,q,
    Matrix.smul_mul,one_mul,trace_smul,trace_smul,trace_transpose,smul_eq_mul,smul_eq_mul,
    mul_assoc]

end CatLib.FusionMultiplicity.NearGroup
