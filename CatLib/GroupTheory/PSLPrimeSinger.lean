/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-12 21:43:15 +08:00
-/
module

public import CatLib.GroupTheory.PSLPrimeAffine
public import CatLib.GroupTheory.PSLPrimeField
public import CatLib.GroupTheory.PSLPrimeLift
public import CatLib.GroupTheory.PSLPrimeOrder

/-! # The Singer subgroup at a prime of full multiplicative order

Let E/F be a degree n extension of finite fields, where q = |F| has
order n modulo p. A Sylow p-subgroup of the cyclic group Eˣ acts on
E by multiplication, with determinant one since p does not divide q−1.
The action stays faithful in PSL because the scalar center has order
dividing q−1. The order bound then makes the image Sylow in PSL.
-/

@[expose] public section
noncomputable section
namespace CatLib.PSLPrime

open Module Matrix Subgroup
open scoped MatrixGroups

universe w
variable {F E : Type*} [Field F] [Field E] [Algebra F E] {n p : ℕ}

/-- The multiplication action of a Sylow subgroup on the extension field. -/
def singerAction (F : Type*) [Field F] [Algebra F E] (T : Sylow p Eˣ) : T →* End F E :=
  (Algebra.lmul F E).toMonoidHom.comp ((Units.coeHom E).comp T.1.subtype)

variable [Finite F] [Fact p.Prime] (β : Basis (Fin n) F E)
    (cop : ¬ p ∣ Nat.card F - 1) (T : Sylow p Eˣ)

include cop in
theorem det_singer (t : T) : LinearMap.det (singerAction F T t) = 1 := by
  let δ := (LinearMap.det.comp (singerAction F T)).toHomUnits
  obtain ⟨a, ha⟩ := T.2 t
  have prime : ¬ p ∣ Nat.card (⊤ : Subgroup Fˣ) := by rwa [card_top, Nat.card_units]
  have eq : δ t = 1 :=
    CyclicSylow.eq_one_of_coprime prime (mem_top _) (by rw [← map_pow, ha, map_one])
  exact congrArg Units.val eq

/-- The p-part of the Singer subgroup lies in SL. -/
def singerSL : T →* SL(n,F) where
  toFun t := matrixOf β (singerAction F T t) (det_singer cop T t)
  map_one' := by
    apply act_injective β
    rw [act_matrixOf, map_one, map_one]
  map_mul' x y := by
    apply act_injective β
    rw [act_matrixOf, map_mul, map_mul, act_matrixOf, act_matrixOf]

theorem singerSL_injective : Function.Injective (singerSL β cop T) := by
  intro t u h
  apply Subtype.ext
  apply Units.ext
  exact Algebra.leftMulMatrix_injective β (congrArg Subtype.val h)

/-- The p-part of the Singer subgroup in the central quotient. -/
def singerPSL : T →* PSL(n,F) :=
  (QuotientGroup.mk' (center SL(n,F))).comp (singerSL β cop T)

theorem singerPSL_injective : Function.Injective (singerPSL β cop T) := by
  have prime : ¬ p ∣ Nat.card (center SL(n,F)) := by
    have dvd : Nat.card (center SL(n,F)) ∣ Nat.card Fˣ := by
      rw [Nat.card_congr (SpecialLinearGroup.center_equiv_rootsOfUnity
        (n := Fin n) (R := F)).toEquiv]
      exact card_subgroup_dvd_card _
    rw [Nat.card_units] at dvd
    exact fun h => cop (h.trans dvd)
  rw [← MonoidHom.ker_eq_bot_iff, eq_bot_iff]
  intro t ht
  have mem : singerSL β cop T t ∈ center SL(n,F) :=
    (QuotientGroup.eq_one_iff _).mp (MonoidHom.mem_ker.mp ht)
  obtain ⟨a, ha⟩ := T.2 t
  apply mem_bot.mpr
  apply singerSL_injective β cop T
  rw [map_one]
  exact CyclicSylow.eq_one_of_coprime prime mem (a := a) (by rw [← map_pow, ha, map_one])

omit [Fact p.Prime] in
/-- At full multiplicative order the Singer construction exhibits
a nontrivial cyclic Sylow p-subgroup of PSL(n,F). -/
theorem singer_sylow (hn : 1 < n) (hp : p.Prime) (cop : ¬ p ∣ Nat.card F)
    (ord : ∀ i : ℕ, p ∣ Nat.card F ^ i - 1 ↔ n ∣ i) :
    p ∣ Nat.card PSL(n,F) ∧ ∃ S : Sylow p PSL(n,F), IsCyclic S := by
  have : Fact p.Prime := ⟨hp⟩
  have units : ¬ p ∣ Nat.card F - 1 := by
    simpa [pow_one] using mt (ord 1).mp (show ¬ n ∣ 1 from
      fun h => hn.ne' (Nat.eq_one_of_dvd_one h))
  obtain ⟨E, _, _, _, _, dim, card⟩ := exists_extension F (show 0 < n by omega)
  obtain ⟨m, hm, bound⟩ := order_bound_of_le hn le_rfl (by omega) hp cop ord
  have dvd := (ord n).mpr dvd_rfl
  rw [← card, ← Nat.card_units] at bound dvd
  obtain ⟨T⟩ := Sylow.nonempty (G := Eˣ) (p := p)
  let β := finBasisOfFinrankEq F E dim
  let f := singerPSL β units T
  have inj : Function.Injective f := singerPSL_injective β units T
  obtain ⟨div, co⟩ := cyclic_index_of_injective hm bound dvd T f inj
  have pg : IsPGroup p f.range := T.2.of_equiv (MonoidHom.ofInjective inj)
  have cyc : IsCyclic f.range := isCyclic_of_surjective _ f.rangeRestrict_surjective
  exact ⟨div, pg.toSylow co, cyc⟩

omit [Fact p.Prime] in
/-- The multiplier test for the prime of full multiplicative order. -/
theorem singer_prime (hn : 1 < n) (hp : p.Prime) (cop : ¬ p ∣ Nat.card F)
    (ord : ∀ i : ℕ, p ∣ Nat.card F ^ i - 1 ↔ n ∣ i) :
    p ∣ Nat.card PSL(n,F) ∧ SatisfiesMp.{w} PSL(n,F) p := by
  have : Fact p.Prime := ⟨hp⟩
  obtain ⟨div, S, _⟩ := singer_sylow hn hp cop ord
  exact ⟨div, SatisfiesMp.of_cyclic S⟩

end CatLib.PSLPrime
