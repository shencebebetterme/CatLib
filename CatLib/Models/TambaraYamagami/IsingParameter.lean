/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-12 16:13:21 +08:00
-/
module

public import CatLib.Models.TambaraYamagami.EquivalenceCriterion
public import Mathlib.RingTheory.RootsOfUnity.PrimitiveRoots
public import Mathlib.FieldTheory.IsAlgClosed.Basic
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.IntervalCases

/-! # The Ising parameter over a field of characteristic zero

In a Tambara–Yamagami category for the group of order two, the
nondegenerate pairing is unique. The scalar can be written as
`(q + q⁻¹) / 2` for a primitive eighth root of unity. This parametrizes
the underlying tensor categories without a choice of ribbon structure.
-/

@[expose] public section
noncomputable section
namespace CatLib.TambaraYamagami
open CategoryTheory
variable {k : Type} [Field k] [CharZero k]

/-- The unique nondegenerate pairing of the group of order two. -/
def isingPairing (k : Type) [Field k] (a b : ZMod 2) : kˣ :=
  if a = 0 ∨ b = 0 then 1 else -1

private theorem cases_two (a : ZMod 2) : a = 0 ∨ a = 1 :=
  (by decide : ∀ a : ZMod 2, a = 0 ∨ a = 1) a

instance : IsNondegenerateBicharacter (isingPairing k) where
  map_add_left a b c := by
    rcases cases_two a with rfl | rfl <;> rcases cases_two b with rfl | rfl <;>
      simp [isingPairing,show (1 + 1 : ZMod 2) = 0 by decide]
    split <;> simp
  map_add_right a b c := by
    rcases cases_two b with rfl | rfl <;> rcases cases_two c with rfl | rfl <;>
      simp [isingPairing,show (1 + 1 : ZMod 2) = 0 by decide]
    split <;> simp
  symm a b := by simp [isingPairing,or_comm]
  eq_zero_of_forall_eq_one a h := by
    by_contra ha
    have eq := congrArg Units.val (h 1)
    norm_num [isingPairing,ha] at eq

omit [CharZero k] in
theorem eq_isingPairing (χ : ZMod 2 → ZMod 2 → kˣ) [IsNondegenerateBicharacter χ] :
    χ = isingPairing k := by
  have add := IsSymmetricBicharacter.map_add_left (χ := χ) 1 1 1
  rw [show (1 + 1 : ZMod 2) = 0 by decide,IsSymmetricBicharacter.map_zero_left (χ := χ)] at add
  have sq : (χ 1 1 : k)^2 = 1 := by
    simpa only [pow_two,Units.val_mul,Units.val_one] using congrArg Units.val add.symm
  have neg : (χ 1 1 : k) = -1 := by
    apply (sq_eq_one_iff.mp sq).resolve_left
    intro h
    apply (one_ne_zero : (1 : ZMod 2) ≠ 0)
    apply IsNondegenerateBicharacter.eq_zero_of_forall_eq_one (χ := χ)
    intro b
    rcases cases_two b with rfl | rfl
    · exact IsSymmetricBicharacter.map_zero_right (χ := χ) _
    · exact Units.ext h
  funext a b
  rcases cases_two a with rfl | rfl <;> rcases cases_two b with rfl | rfl <;>
    simp [isingPairing, IsSymmetricBicharacter.map_zero_right, IsSymmetricBicharacter.map_zero_left]
  exact Units.ext neg

/-- The two choices of scalar, indexed by primitive eighth roots. -/
def isingTau (q : k) (_ : IsPrimitiveRoot q 8) : k := (q + q⁻¹) / 2

instance (q : k) (hq : IsPrimitiveRoot q 8) : IsParameterPair (isingPairing k) (isingTau q hq) where
  card_mul_sq := by
    have hn : q ≠ 0 := hq.ne_zero (by decide)
    have fourth : q ^ 4 = -1 := by
      apply (sq_eq_one_iff.mp ?_).resolve_left (hq.pow_ne_one_of_pos_of_lt (by decide) (by decide))
      rw [← pow_mul]
      exact hq.pow_eq_one
    rw [ZMod.card]
    norm_num [isingTau]
    field_simp
    linear_combination fourth

/-- Every normalized scalar arises from an eighth root of exact order eight. -/
theorem exists_isingTau [IsAlgClosed k] (τ : k) (h : 2 * τ ^ 2 = 1) :
    ∃ q : k, ∃ hq : IsPrimitiveRoot q 8, τ = isingTau q hq := by
  obtain ⟨i,hi⟩ := IsAlgClosed.exists_pow_nat_eq (-1 : k) (by decide : 0 < 2)
  let q := τ * (1 + i)
  have sq : q ^ 2 = i := by
    dsimp [q]
    linear_combination i * h + τ ^ 2 * hi
  have fourth : q ^ 4 = -1 := by rw [show 4 = 2 * 2 by rfl,pow_mul,sq,hi]
  have eighth : q ^ 8 = 1 := by rw [show 8 = 4 * 2 by rfl,pow_mul,fourth,neg_sq,one_pow]
  have prim : IsPrimitiveRoot q 8 := by
    rw [IsPrimitiveRoot.iff_orderOf]
    have div := orderOf_dvd_of_pow_eq_one eighth
    have alt : ∀ n : ℕ, n ∣ 8 → n ∣ 4 ∨ n = 8 := by
      intro n hd
      have le := Nat.le_of_dvd (by decide) hd
      interval_cases n <;> norm_num at *
    refine (alt _ div).resolve_left fun d => ?_
    have eq := (orderOf_dvd_iff_pow_eq_one.mp d).symm.trans fourth
    norm_num at eq
  refine ⟨q,prim,?_⟩
  have inv : q⁻¹ = τ * (1 - i) := by
    apply inv_eq_of_mul_eq_one_right
    dsimp [q]
    linear_combination h - τ ^ 2 * hi
  rw [isingTau,inv]
  dsimp [q]
  ring

/-- Two root labels give equivalent linear tensor categories exactly when
the sums of the roots and their inverses coincide. -/
theorem ising_equivalent_iff {q r : k} (hq : IsPrimitiveRoot q 8) (hr : IsPrimitiveRoot r 8) :
    (∃ e : Category (isingPairing k) (isingTau q hq) ≌ Category (isingPairing k) (isingTau r hr),
      Nonempty e.functor.Monoidal ∧ e.functor.Linear k) ↔ q + q⁻¹ = r + r⁻¹ := by
  rw [equivalent_iff]
  exact ⟨fun ⟨eq,_⟩ => (div_left_inj' (by norm_num : (2 : k) ≠ 0)).mp eq.symm,
    fun eq => ⟨congrArg (· / (2 : k)) eq.symm,AddEquiv.refl _,fun _ _ => rfl⟩⟩

end CatLib.TambaraYamagami
