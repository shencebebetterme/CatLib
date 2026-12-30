/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 07:02:42 +08:00
-/
module

public import CatLib.FusionCategory.NearGroup.Actions

/-! # Reciprocal matrix identities at the two vacuum channels -/

@[expose] public section
noncomputable section
namespace CatLib.FusionMultiplicity.NearGroup
open CategoryTheory
open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 950000

variable {I M G k : Type} [Field k] [Fintype I] [DecidableEq I] [Fintype M] [DecidableEq M]
  [AddCommGroup G] {N : Rules I M} (S : NearGroup N G) (R : N.Recoupling k)
set_option quotPrecheck false
local notation "ℓ" => S.line
local notation "X" => S.star
local notation "u" => N.unitSlot

open Matrix

omit [Fintype I] [Fintype M] in
theorem xx_left (a : G) (y : I) (i : M) (h : N.allows X y (ℓ a) i) : y = X := by
  rcases S.cover y with e|⟨b,rfl⟩
  · exact e
  · exact (S.ne a ((S.xg ..).mp h).1).elim

omit [Fintype I] [Fintype M] in
theorem xx_right (a : G) (y : I) (i : M) (h : N.allows y X (ℓ a) i) : y = X := by
  rcases S.cover y with e|⟨b,rfl⟩
  · exact e
  · exact (S.ne a ((S.gx ..).mp h).1).elim

local notation "J" => S.rotation R 0
local notation "V" => S.cup R 0
local notation "W" => S.cap R 0
local notation "t" => S.cross R 0 0

theorem rotation_cup_cap : Jᵀ * V * W = t • (1 : Matrix M M k) := by
  ext i j
  have eq := R.pentagon_at X X X X X (ℓ 0) X X (ℓ 0) u u j i u u X
    (fun y w q v _ _ f => S.xx_right 0 y v f)
  simp only [S.sum_xxx,S.sum_xxg,S.sum_gx] at eq
  change (∑ w, ∑ q, V w q * W q j * J w i) = S.left R 0 j i * t at eq
  rw [S.left_zero,Matrix.one_apply,mul_comm,Finset.sum_comm] at eq
  simp only [Matrix.mul_apply,Matrix.transpose_apply,Matrix.smul_apply,smul_eq_mul,
    Matrix.one_apply,Finset.sum_mul]
  simp only [eq_comm (a := j) (b := i)] at eq
  refine Eq.trans ?_ eq
  apply Finset.sum_congr rfl
  intro q _
  apply Finset.sum_congr rfl
  intro w _
  ring

theorem rotation_cap_cup : J * W * V = t • (1 : Matrix M M k) := by
  ext i j
  have eq := R.pentagon_at X X X X X X (ℓ 0) (ℓ 0) X i u u u u j X
    (fun y w q v _ f _ => S.xx_left 0 y q f)
  simp only [S.sum_xxx,S.sum_xxg,S.sum_xg] at eq
  change (∑ w, ∑ v, J i w * V v j * W w v) = t * S.right R 0 i j at eq
  rw [S.right_zero,Finset.sum_comm] at eq
  simpa only [Matrix.mul_apply,Matrix.smul_apply,smul_eq_mul,Finset.sum_mul,
    mul_assoc,mul_comm (V _ j)] using eq

theorem cap_cup_transpose : W * Vᵀ = t • (J * J) := by
  ext i j
  have eq := R.pentagon_at X X X X X X (ℓ 0) X (ℓ 0) i u u j u u X
    (fun y w q v _ f _ => S.xx_left 0 y q f)
  simp only [S.sum_xxx,S.sum_xxg] at eq
  change (∑ w, J i w * t * J w j) = ∑ v, V j v * W i v at eq
  simpa only [Matrix.mul_apply,Matrix.transpose_apply,Matrix.smul_apply,smul_eq_mul,
    Finset.mul_sum,mul_comm _ t,mul_assoc,mul_comm (V j _)] using eq.symm

end CatLib.FusionMultiplicity.NearGroup
