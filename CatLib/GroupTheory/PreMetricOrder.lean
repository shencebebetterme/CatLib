/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 11:38:07 +08:00
-/
module

public import CatLib.GroupTheory.PreMetricRadical
public import Mathlib.GroupTheory.Perm.Cycle.Type
public import Mathlib.Algebra.CharP.Frobenius

/-! # Orders of finite groups separated by characters

Separation by characters forces the order of the group to remain
nonzero in the field. This applies to the polar pairing on a metric
group, without imposing any assumption on roots of unity.
-/

public section
namespace CatLib
variable {k G : Type*} [Field k] [Group G] [Finite G]

theorem card_ne_zero_of_separating_characters {ι : Type*} (χ : ι → G →* kˣ)
    (sep : ∀ g : G, (∀ i, χ i g = 1) → g = 1) : (Nat.card G : k) ≠ 0 := by
  intro h
  have d := (CharP.cast_eq_zero_iff k (ringChar k) _).mp h
  rcases CharP.char_is_prime_or_zero k (ringChar k) with hp | hp
  · let : Fact (ringChar k).Prime := ⟨hp⟩
    obtain ⟨x,hx⟩ := exists_prime_orderOf_dvd_card' (G := G) (ringChar k) d
    apply hp.ne_one
    rw [← hx, orderOf_eq_one_iff]
    apply sep
    intro i
    apply Units.ext
    apply sub_eq_zero.mp
    apply eq_zero_of_pow_eq_zero (n := ringChar k)
    rw [sub_pow_char, ← Units.val_pow_eq_pow_val, ← map_pow, ← hx,
      pow_orderOf_eq_one, map_one, Units.val_one, one_pow, sub_self]
  · rw [hp, zero_dvd_iff] at d
    exact Nat.card_pos.ne' d

namespace PreMetricForm
open AbelianThreeCocycle
variable {A : Type*} [CommGroup A] [Finite A] (Q : PreMetricForm k A)

/-- The nondegenerate part of the polar pairing has order prime to
the characteristic, even if the original group has torsion in it. -/
theorem radical_index_ne_zero : (Q.radical.index : k) ≠ 0 := by
  let b := bilinear Q.toQuadraticForm
  let : Finite b.range := Finite.of_surjective b.rangeRestrict b.rangeRestrict_surjective
  change (b.ker.index : k) ≠ 0
  rw [Subgroup.index_ker]
  apply card_ne_zero_of_separating_characters (fun a : A => (MonoidHom.eval a).comp b.range.subtype)
  exact fun x h => Subtype.ext (MonoidHom.ext h)

theorem IsMetric.card_ne_zero {Q : PreMetricForm k A} (nd : Q.IsMetric) :
    (Nat.card A : k) ≠ 0 :=
  by simpa [Q.isMetric_iff_radical_eq_bot.mp nd] using Q.radical_index_ne_zero

end PreMetricForm
end CatLib
