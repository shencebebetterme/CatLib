/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-12 19:49:57 +08:00
-/
module

public import CatLib.RepresentationTheory.Projective.Centralizer
public import Mathlib.GroupTheory.Abelianization.Defs
public import Mathlib.GroupTheory.IsPerfect

/-! # The scalar commutator of projective lifts

Commuting elements in the group need not have commuting projective lifts.
Their scalar commutator is multiplicative in each variable when the other
is fixed. In particular, a perfect subgroup centralizes the projective
lifts of its centralizer.
-/

@[expose] public section
namespace CatLib.ProjectiveRep

open Module

variable {k G : Type*} [Field k] [Group G] {ψ : G → G → kˣ}
  (X : ProjectiveRep ψ) [Nontrivial X.V]

/-- For a commuting pair the ratio of the multipliers measures the failure
of the lifts to commute. -/
def commutatorScalar (ψ : G → G → kˣ) (a x : G) : kˣ := ψ a x / ψ x a

include X

theorem multiplier_assoc (a b c : G) :
    ψ a b * ψ (a*b) c = ψ b c * ψ a (b*c) := by
  have eq := mul_assoc (X.ρ a) (X.ρ b) (X.ρ c)
  rw [X.ρ_mul, smul_mul_assoc, X.ρ_mul, X.ρ_mul b c, mul_smul_comm,
    X.ρ_mul, smul_smul, smul_smul, mul_assoc a b c] at eq
  have hu : IsUnit (X.ρ (a * (b*c))) := (End.isUnit_iff _).mpr (X.ρ_bijective _)
  exact Units.ext (smul_left_injective k hu.ne_zero eq)

/-- The scalar commutator is multiplicative on the centralizer. -/
theorem commutatorScalar_mul {a b x : G} (ha : Commute a x) (hb : Commute b x) :
    commutatorScalar ψ (a*b) x = commutatorScalar ψ a x * commutatorScalar ψ b x := by
  unfold commutatorScalar
  rw [div_mul_div_comm, div_eq_div_iff_mul_eq_mul]
  apply mul_left_cancel (a := ψ a b)
  calc
    _ = (ψ a b * ψ (a*b) x) * (ψ x a * ψ x b) := by ac_rfl
    _ = (ψ b x * ψ a (x*b)) * (ψ x a * ψ x b) := by rw [X.multiplier_assoc, hb.eq]
    _ = ψ b x * ψ x a * (ψ x b * ψ a (x*b)) := by ac_rfl
    _ = ψ b x * ψ x a * (ψ a x * ψ (x*a) b) := by rw [← X.multiplier_assoc a x b, ha.eq]
    _ = ψ a x * ψ b x * (ψ x a * ψ (x*a) b) := by ac_rfl
    _ = _ := by rw [X.multiplier_assoc x a b]; ac_rfl

theorem commutatorScalar_one (x : G) : commutatorScalar ψ 1 x = 1 := by
  have h := X.commutatorScalar_mul (Commute.one_left x) (Commute.one_left x)
  rw [one_mul] at h
  exact mul_left_cancel (show commutatorScalar ψ 1 x * commutatorScalar ψ 1 x =
    commutatorScalar ψ 1 x * 1 by rw [← h, mul_one])

theorem commutatorScalar_pow {a x : G} (h : Commute a x) (m : ℕ) :
    commutatorScalar ψ (a^m) x = commutatorScalar ψ a x ^ m := by
  induction m with
  | zero => rw [pow_zero, pow_zero, X.commutatorScalar_one]
  | succ m ih => rw [pow_succ, pow_succ, X.commutatorScalar_mul (h.pow_left m) h, ih]

omit X [Nontrivial X.V] [Group G] in
theorem commutatorScalar_swap (ψ : G → G → kˣ) (a x : G) :
    commutatorScalar ψ a x = (commutatorScalar ψ x a)⁻¹ := by
  simp [commutatorScalar]

/-- Coprime powers detect whether two lifts commute. -/
theorem commutatorScalar_eq_one_of_coprime {a x : G} (h : Commute a x) {m : ℕ}
    (cop : Nat.Coprime (orderOf x) m) (hm : commutatorScalar ψ (a ^ m) x = 1) :
    commutatorScalar ψ a x = 1 := by
  rw [X.commutatorScalar_pow h] at hm
  have hx : commutatorScalar ψ a x ^ orderOf x = 1 := by
    rw [commutatorScalar_swap, inv_pow, ← X.commutatorScalar_pow h.symm,
      pow_orderOf_eq_one, X.commutatorScalar_one, inv_one]
  exact orderOf_eq_one_iff.mp (Nat.eq_one_of_dvd_coprimes cop
    (orderOf_dvd_of_pow_eq_one hx) (orderOf_dvd_of_pow_eq_one hm))

/-- The scalar commutator character on any subgroup of the centralizer. -/
def commutatorCharacter (H : Subgroup G) (x : G) (h : ∀ a : H, Commute (a : G) x) :
    H →* kˣ where
  toFun a := commutatorScalar ψ a x
  map_one' := X.commutatorScalar_one x
  map_mul' a b := X.commutatorScalar_mul (h a) (h b)

/-- A commuting perfect subgroup contributes no scalar commutators. -/
theorem commutatorScalar_perfect (H : Subgroup G) [Group.IsPerfect H] {x : G}
    (h : ∀ a : H, Commute (a : G) x) (a : H) :
    commutatorScalar ψ x a = 1 := by
  have e : commutatorScalar ψ a x = 1 :=
    Abelianization.commutator_subset_ker (X.commutatorCharacter H x h) Group.IsPerfect.mem_commutator
  rw [commutatorScalar_swap, e, inv_one]

omit [Nontrivial X.V] in
theorem commute_of_commutatorScalar_eq_one {a x : G} (h : Commute a x)
    (e : commutatorScalar ψ a x = 1) : Commute (X.ρ a) (X.ρ x) := by
  have hψ := div_eq_one.mp e
  exact show X.ρ a * X.ρ x = X.ρ x * X.ρ a by rw [X.ρ_mul, X.ρ_mul, h.eq, hψ]

end CatLib.ProjectiveRep
