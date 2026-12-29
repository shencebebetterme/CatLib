/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 06:17:51 +08:00
-/
module

public import CatLib.NumberTheory.CyclotomicFieldCharacters
public import CatLib.NumberTheory.FixedField
public import Mathlib.NumberTheory.DirichletCharacter.Basic
import Mathlib.Tactic.IntervalCases

/-! # The first conductor of a cyclic quintic field

If a nontrivial character of a cyclic group of order five pulls back
to a Dirichlet character of conductor below 25, the group quotient
already factors through level 11. This gives the field containment used
in Palcoux, *Grothendieck rings of complex fusion categories, rank 5*,
§§6.4 and 14.2 (pp. 13–14 and 28).
-/

@[expose] public section
noncomputable section
namespace CatLib
open DirichletCharacter IntermediateField
open scoped Classical IntermediateField
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 520000

namespace QuinticConductor

variable {N : ℕ} [NeZero N] {G : Type*} [Group G]
    (π : (ZMod N)ˣ →* G) (onto : Function.Surjective π)
    (card : Nat.card G = 5) (η : G →* ℂˣ) (ne : η ≠ 1)
/-- A character of a finite quotient, viewed as a Dirichlet character. -/
def pullback : DirichletCharacter ℂ N := MulChar.ofUnitHom (η.comp π)
local notation "χ" => pullback π η

omit [NeZero N] in
private theorem factor (u : (ZMod N)ˣ) :
    η (π u) = (χ).primitiveCharacter.toUnitHom (ZMod.unitsMap (χ).conductor_dvd_level u) := by
  have val : η (π u) = (χ).toUnitHom u := by
    apply Units.ext
    change (η (π u) : ℂ) = (χ) u
    rw [pullback, MulChar.ofUnitHom_coe]
    rfl
  rw [val]
  conv_lhs => rw [← (χ).changeLevel_primitiveCharacter]
  rw [changeLevel_toUnitHom]
  rfl

include onto card ne in
theorem conductor_sizes : (χ).conductor = 11 ∨ (χ).conductor = 22 ∨ 25 ≤ (χ).conductor := by
  have moved : ∃ u, η (π u) ≠ 1 := by
    by_contra! every
    apply ne
    ext g
    obtain ⟨u, rfl⟩ := onto g
    exact congrArg Units.val (every u)
  obtain ⟨u, hu⟩ := moved
  have ord : orderOf (η (π u)) = 5 := by
    let : Fact (Nat.Prime 5) := ⟨Nat.prime_five⟩
    exact orderOf_eq_prime (by rw [← map_pow, ← card, pow_card_eq_one', map_one]) hu
  let c := (χ).conductor
  have nz : NeZero c := ⟨(χ).conductor_ne_zero⟩
  have div : 5 ∣ c.totient := by
    rw [← ord, factor, ← ZMod.card_units_eq_totient]
    exact orderOf_dvd_of_pow_eq_one (by rw [← map_pow, pow_card_eq_one, map_one])
  change c = 11 ∨ c = 22 ∨ 25 ≤ c
  by_cases small : c < 25
  · have r (n : ℕ) (lo : 0 < n) (hi : n < 25) (d : 5 ∣ n.totient) :
        n = 11 ∨ n = 22 := by
      interval_cases n <;> first | decide +kernel | exfalso; revert d; decide +kernel
    exact (r c (NeZero.pos c) small div).imp_right Or.inl
  · omega

include card ne in
theorem detects {g : G} (eq : η g = 1) : g = 1 := by
  have f : Finite G := Nat.finite_of_card_ne_zero (by omega)
  have dvd := η.ker.card_subgroup_dvd_card
  rw [card] at dvd
  rcases (Nat.dvd_prime Nat.prime_five).mp dvd with small | large
  · have hg : g ∈ η.ker := eq
    rwa [η.ker.eq_bot_of_card_eq small, Subgroup.mem_bot] at hg
  · have top := η.ker.eq_top_of_card_eq (large.trans card.symm)
    apply False.elim
    apply ne
    exact DFunLike.ext _ _ (fun x => show x ∈ η.ker from top.symm ▸ Subgroup.mem_top x)

include onto card ne in
theorem small_level (small : (χ).conductor < 25) :
    11 ∣ N ∧ ∀ h : 11 ∣ N, ∀ u : (ZMod N)ˣ, ZMod.unitsMap h u = 1 → π u = 1 := by
  have size := conductor_sizes π onto card η ne
  have d : 11 ∣ (χ).conductor := by rcases size with e | e | e <;> omega
  let : NeZero (χ).conductor := ⟨(χ).conductor_ne_zero⟩
  have inj : Function.Injective (ZMod.unitsMap d) := by
    have eq : Fintype.card (ZMod (χ).conductor)ˣ = Fintype.card (ZMod 11)ˣ := by
      rw [ZMod.card_units_eq_totient, ZMod.card_units_eq_totient]
      rcases size with e | e | e
      · rw [e]
      · rw [e]; decide +kernel
      · omega
    exact ((Fintype.bijective_iff_surjective_and_card _).mpr
      ⟨ZMod.unitsMap_surjective d, eq⟩).1
  refine ⟨d.trans (χ).conductor_dvd_level, fun h u hu => detects card η ne ?_⟩
  rw [factor]
  have eq : ZMod.unitsMap (χ).conductor_dvd_level u = 1 := by
    apply inj
    rw [map_one, ← MonoidHom.comp_apply, ZMod.unitsMap_comp]
    exact hu
  rw [eq, map_one]

end QuinticConductor
end CatLib
