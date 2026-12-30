/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 07:07:12 +08:00
-/
module

public import CatLib.FusionCategory.NearGroup.SignedRotation
public import CatLib.FusionCategory.NearGroup.TraceProjection

/-! # Nondegeneracy without unitarity -/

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

variable {S R}

/-- Radical of the scalar bicharacter read from the mixed associator. -/
def Normal.radical (h : S.Normal R) : AddSubgroup G where
  carrier := {a | ∀ b, S.gXg R a b = 1}
  zero_mem' := S.gXg_zero R
  add_mem' {a b} ha hb c := by rw [h.gXg_add,ha c,hb c,mul_one]
  neg_mem' {a} ha b := by
    have e := h.gXg_add (-a) a b
    rw [neg_add_cancel,S.gXg_zero,ha b,mul_one] at e
    exact e.symm

open Matrix
local notation "J" => S.rotation R 0
local notation "V" => S.cup R 0
local notation "W" => S.cap R 0
local notation "t" => S.cross R 0 0

variable [Fintype G] (h : S.Normal R) (vac : S.cross R 0 0 ≠ 0)
  {ε : ℂ} (sign : ε ^ 2 = 1)
  (mass : (Fintype.card G : ℂ) * S.cross R 0 0 ^ 2 +
    ε * (Fintype.card M : ℂ) * S.cross R 0 0 = 1)
include h vac sign mass

/-- For a radical element the invertible contribution to the vacuum
trace is independent of the group element. -/
theorem Normal.radical_trace (a : h.radical) :
    ε * t * (S.left R (-a.val)).trace + Fintype.card G * t ^ 2 =
      if a = 0 then 1 else 0 := by
  have e := h.raw_trace vac a.val
  have eq (g : G) : S.cross R a.val g = t := by
    simpa only [a.property g,mul_one] using h.cross_mul a.val g
  rw [h.translated_trace vac sign mass] at e
  have w : a.val = 0 ↔ a = 0 := ⟨fun w => Subtype.ext w,fun w => by rw [w]; rfl⟩
  simpa only [eq,Finset.sum_const,Finset.card_univ,nsmul_eq_mul,sq,w] using e

/-- An irrational exceptional dimension forces nondegeneracy of the
mixed bicharacter. The proof averages over the radical and uses the
integrality of the rank of the invariant projector. Compare Izumi,
*A Cuntz algebra approach to the classification of near-group categories*,
§3. The argument here uses no Hilbert structure. -/
theorem Normal.nondegenerate (irr : ∀ z : ℚ, ε * t ≠ (z : ℂ))
    (a : G) (ha : ∀ b, S.gXg R a b = 1) : a = 0 := by
  classical
  let D := h.radical
  have small : Fintype.card D = 1 := by
    by_contra ne
    obtain ⟨r,hr⟩ := representation_trace (fun a : D => S.left R (-a.val)) (by
      intro a b
      rw [AddSubgroup.coe_add,neg_add,h.left_add])
    have e := congrArg (fun f : D → ℂ => ∑ a, f a)
      (funext (h.radical_trace vac sign mass))
    rw [Finset.sum_add_distrib,← Finset.mul_sum,hr,Finset.sum_const,
      Finset.card_univ,nsmul_eq_mul] at e
    rw [Finset.sum_ite_eq',ite_eq_left (Finset.mem_univ _)] at e
    have w : (Fintype.card D : ℂ) ≠ 1 := by exact_mod_cast ne
    have den : (Fintype.card G : ℂ) * ((Fintype.card D : ℂ) - 1) ≠ 0 :=
      mul_ne_zero (Nat.cast_ne_zero.mpr Fintype.card_ne_zero) (sub_ne_zero.mpr w)
    apply irr (((Fintype.card M : ℚ) - Fintype.card D * r) /
      (Fintype.card G * ((Fintype.card D : ℚ) - 1)))
    push_cast
    apply (eq_div_iff den).mpr
    apply mul_right_cancel₀ vac
    linear_combination ε * (e - mass) + ((Fintype.card M : ℂ) - Fintype.card D * r) * t * sign
  have sub := Fintype.card_le_one_iff_subsingleton.mp small.le
  exact congrArg Subtype.val (sub.elim (⟨a,ha⟩ : D) 0)

end CatLib.FusionMultiplicity.NearGroup
