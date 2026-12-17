/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-12 22:25:52 +08:00
-/
module

public import CatLib.GroupTheory.UnitaryArithmetic
public import CatLib.GroupTheory.UnitarySinger
public import CatLib.GroupTheory.CyclicSylowTransfer

/-! # A cyclic Sylow subgroup in a unitary central quotient

The odd degree Singer subgroup is disjoint from the center. Its order
contains the full p-part even of the ambient general linear group.
This proves the multiplier test without a unitary order formula.
-/

public section
namespace CatLib
open Matrix Subgroup
open scoped MatrixGroups

/-- Projective special unitary group for the standard Hermitian form.
The underlying field carries its specified involution. -/
abbrev ProjectiveSpecialUnitaryGroup (ι F : Type*) [Fintype ι] [DecidableEq ι]
    [Field F] [StarRing F] :=
  specialUnitaryGroup ι F ⧸ center (specialUnitaryGroup ι F)

namespace Unitary
universe w
variable {F : Type*} [Field F] [Finite F] [StarRing F] {q d p n : ℕ}

local notation "SU" => specialUnitaryGroup (Fin n) F

omit [Finite F] in
theorem order_dvd_gl (N : Subgroup SU) [N.Normal] :
    Nat.card (SU ⧸ N) ∣ Nat.card (GL (Fin n) F) := by
  let f := (specialUnitaryGroup (Fin n) F).subtype.toHomUnits
  exact (card_quotient_dvd_card N).trans (card_dvd_of_injective f
    (fun _ _ e => Subtype.ext (congrArg Units.val e)))

theorem unitary_sylow (hq : 2 ≤ q) (card : Nat.card F = q^2) (star_pow : ∀ x : F, star x = x^q)
    (hd : 3 ≤ d) (odd : Odd d) (lo : d ≤ n) (hi : n < 2*d)
    (hp : p.Prime) (cop : ¬ p ∣ q) (ord : ∀ i : ℕ, p ∣ q^i - 1 ↔ 2*d ∣ i)
    (N : Subgroup SU) [N.Normal] (cent : N ≤ center SU) :
    p ∣ Nat.card (SU ⧸ N) ∧ ∃ P : Sylow p (SU ⧸ N), IsCyclic P := by
  have : Fact p.Prime := ⟨hp⟩
  obtain ⟨T, _, _, _, pg, m, f, cm, size, _, disj⟩ :=
    exists_singer_subgroup hq card star_pow hd odd lo hp ord
  let g := (QuotientGroup.mk' N).comp f
  have inj : Function.Injective g := by
    rw [← MonoidHom.ker_eq_bot_iff, eq_bot_iff]
    intro t ht
    exact mem_bot.mpr (disj t (cent ((QuotientGroup.eq_one_iff _).mp (MonoidHom.mem_ker.mp ht))))
  have eq : Nat.card g.range = Nat.card T := (Nat.card_congr (MonoidHom.ofInjective inj).toEquiv).symm
  have dt := (ord (2*d)).mpr dvd_rfl
  rw [size] at dt
  obtain ⟨a, ca, bound⟩ := unitary_order_factor card hd lo hi hp cop ord (order_dvd_gl N)
  rw [← g.range.index_mul_card, eq, size, ← mul_assoc] at bound
  have index : ¬ p ∣ g.range.index := fun t =>
    hp.not_dvd_mul ca cm (t.trans (Nat.dvd_of_mul_dvd_mul_right Nat.card_pos bound))
  have hit := (hp.dvd_mul.mp dt).resolve_left cm
  have pgroup : IsPGroup p g.range := pg.of_equiv (MonoidHom.ofInjective inj)
  have cyc : IsCyclic g.range := isCyclic_of_surjective _ g.rangeRestrict_surjective
  refine ⟨?_, pgroup.toSylow index, cyc⟩
  rw [← g.range.index_mul_card, eq]
  exact dvd_mul_of_dvd_right hit _

theorem unitary_multiplier (hq : 2 ≤ q) (card : Nat.card F = q^2) (star_pow : ∀ x : F, star x = x^q)
    (hd : 3 ≤ d) (odd : Odd d) (lo : d ≤ n) (hi : n < 2*d)
    (hp : p.Prime) (cop : ¬ p ∣ q) (ord : ∀ i : ℕ, p ∣ q^i - 1 ↔ 2*d ∣ i)
    (N : Subgroup SU) [N.Normal] (cent : N ≤ center SU) :
    p ∣ Nat.card (SU ⧸ N) ∧ SatisfiesMp.{w} (SU ⧸ N) p := by
  have : Fact p.Prime := ⟨hp⟩
  obtain ⟨div, P, _⟩ := unitary_sylow hq card star_pow hd odd lo hi hp cop ord N cent
  exact ⟨div, SatisfiesMp.of_cyclic P⟩

end Unitary
end CatLib
