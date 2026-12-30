/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 07:16:51 +08:00
-/
module

public import CatLib.FusionCategory.NearGroup.Radical
public import CatLib.FusionCategory.NearGroup.Weyl

/-! # Fourier decomposition of a finite near-group Weyl pair -/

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

open Matrix Module
local notation "L" => S.left R
local notation "T" => S.middle R
local notation "β" => S.gXg R

/-- The multiplicity space of the trivial character for the left action. -/
def invariants : Submodule ℂ (M → ℂ) where
  carrier := {v | ∀ a, v ᵥ* L a = v}
  zero_mem' a := by rw [zero_vecMul]
  add_mem' := by
    intro v w hv hw a
    rw [add_vecMul,hv a,hw a]
  smul_mem' := by
    intro z v hv a
    rw [smul_vecMul,hv a]

variable [Fintype G]

def average (v : M → ℂ) := (Fintype.card G : ℂ)⁻¹ • ∑ a, v ᵥ* L a

variable {S R} (h : S.Normal R)
include h

theorem Normal.average_mem (v : M → ℂ) : S.average R v ∈ S.invariants R := by
  intro a
  rw [average,smul_vecMul,sum_vecMul]
  simp_rw [vecMul_vecMul,← h.left_add]
  exact congrArg ((Fintype.card G : ℂ)⁻¹ • ·)
    (Equiv.sum_comp (Equiv.addRight a) (fun g => v ᵥ* L g))

omit [Fintype G] in
theorem Normal.middle_plus (a b : G) : T a * T b = T (a+b) := by
  rw [add_comm,h.middle_add]

variable (sep : ∀ a, (∀ b, S.gXg R a b = 1) → a = 0)
include sep

theorem Normal.sum_phase (a : G) :
    ∑ b, β a b = if a = 0 then (Fintype.card G : ℂ) else 0 := by
  by_cases ha : a = 0
  · simp [ha,S.gXg_zero]
  rw [ite_eq_right ha]
  obtain ⟨c,hc⟩ := not_forall.mp (mt (sep a) ha)
  have eq := Equiv.sum_comp (Equiv.addLeft c) (β a)
  change ∑ b, β a (c+b) = _ at eq
  simp_rw [h.gXg_add',← Finset.mul_sum] at eq
  exact (mul_eq_zero.mp (show (β a c - 1) * (∑ b, β a b) = 0 by
    rw [sub_mul,one_mul,eq,sub_self])).resolve_left (sub_ne_zero.mpr hc)

theorem Normal.sum_phase' (a : G) :
    ∑ b, β b a = if a = 0 then (Fintype.card G : ℂ) else 0 := by
  simp_rw [h.symmetric _ a]
  exact h.sum_phase sep a

omit sep [Fintype G] h in
theorem eigen_shift (v : S.invariants R) (a b : G) :
    ((v : M → ℂ) ᵥ* T a) ᵥ* L b = β b a • ((v : M → ℂ) ᵥ* T a) := by
  rw [vecMul_vecMul _ (T a) (L b),← S.left_middle,vecMul_smul,← vecMul_vecMul,v.property b]

theorem Normal.average_shift (v : S.invariants R) (a : G) :
    S.average R ((v : M → ℂ) ᵥ* T a) = if a = 0 then v.val else 0 := by
  rw [average]
  simp_rw [eigen_shift v,← Finset.sum_smul,h.sum_phase' sep]
  have pos : (Fintype.card G : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  by_cases ha : a = 0
  · simp [ha,S.middle_zero,smul_smul,pos]
  · simp [ha]

theorem Normal.sum_average (v : M → ℂ) :
    ∑ a, S.average R (v ᵥ* T a) ᵥ* T (-a) = v := by
  have e (a b : G) :
      v ᵥ* T a ᵥ* L b ᵥ* T (-a) = β b a • (v ᵥ* L b) := by
    rw [vecMul_vecMul _ (T a) (L b),← S.left_middle,vecMul_smul,smul_vecMul,vecMul_vecMul,
      mul_assoc,h.middle_plus,add_neg_cancel,S.middle_zero,mul_one]
  simp_rw [average,smul_vecMul,sum_vecMul,e]
  rw [← Finset.smul_sum,Finset.sum_comm]
  simp_rw [← Finset.sum_smul,h.sum_phase sep]
  have pos : (Fintype.card G : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  simp [ite_smul,S.left_zero,smul_smul,pos]

theorem Normal.average_sum (v : G → S.invariants R) (a : G) :
    S.average R ((∑ b, (v b).val ᵥ* T (-b)) ᵥ* T a) = (v a).val := by
  rw [sum_vecMul]
  simp_rw [vecMul_vecMul,h.middle_plus]
  unfold average
  simp_rw [sum_vecMul]
  rw [Finset.sum_comm,Finset.smul_sum,Finset.sum_eq_single a]
  · change S.average R _ = _
    rw [h.average_shift sep,neg_add_cancel,ite_eq_left rfl]
  · intro b _ ne
    change S.average R _ = _
    rw [h.average_shift sep,ite_eq_right]
    exact fun e => ne (neg_add_eq_zero.mp e)
  · simp

/-- Every vector decomposes uniquely as a sum of middle translates
of invariant vectors. No positivity is used in this decomposition. -/
def Normal.decomposition : (G → S.invariants R) ≃ₗ[ℂ] (M → ℂ) where
  toFun v := ∑ a, (v a).val ᵥ* T (-a)
  invFun v a := ⟨S.average R (v ᵥ* T a),h.average_mem _⟩
  left_inv v := funext fun a => Subtype.ext (h.average_sum sep v a)
  right_inv := h.sum_average sep
  map_add' v w := by simp [add_vecMul,Finset.sum_add_distrib]
  map_smul' z v := by simp [smul_vecMul,Finset.smul_sum]

end CatLib.FusionMultiplicity.NearGroup
