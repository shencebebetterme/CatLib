/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-12 21:13:11 +08:00
-/
module

public import CatLib.GroupTheory.SimpleIndexBound
public import Mathlib.LinearAlgebra.Projectivization.PSL.PSL2
public import Mathlib.FieldTheory.Finite.Basic
import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Card

/-!
# Rank two special linear groups in the Howlett–Isaacs argument

Odd prime divisors of the orders of the two tori of SL₂ survive passage
to PSL₂, whose central kernel is a 2-group. A cyclic subgroup of index
prime to p already suffices for the multiplier test.
-/

public section
namespace CatLib.PSL2Prime

open Subgroup Matrix
open scoped MatrixGroups

universe w

/-- If a cyclic subgroup has index prime to p, a Sylow p-subgroup of
that subgroup is also Sylow in the whole group. -/
theorem multiplier_of_cyclic_index {G : Type*} [Group G] [Finite G]
    (H : Subgroup G) [IsCyclic H] {p : ℕ} (hp : p.Prime)
    (cop : ¬ p ∣ H.index) : SatisfiesMp.{w} G p := by
  have : Fact p.Prime := ⟨hp⟩
  obtain ⟨P⟩ := Sylow.nonempty (G := H) (p := p)
  have hi : ¬ p ∣ (P.1.map H.subtype).index := by
    rw [index_map_subtype, hp.dvd_mul]
    exact not_or.mpr ⟨P.not_dvd_index, cop⟩
  let Q := (P.2.map H.subtype).toSylow hi
  have : IsCyclic Q :=
    isCyclic_of_surjective _ (H.subtype.subgroupMap_surjective P.1)
  exact SatisfiesMp.of_cyclic Q

variable {F : Type*} [Field F] [Finite F]

/-- The order formula written to display the two torus orders. -/
theorem card_sl_two (F : Type*) [Field F] [Finite F] :
    Nat.card SL(2, F) = Nat.card F * (Nat.card F + 1) * (Nat.card F - 1) := by
  let := Fintype.ofFinite F
  let q := Fintype.card F
  have hq : 1 < q := Fintype.one_lt_card_iff_nontrivial.mpr inferInstance
  rw [card_SL_field, Nat.card_eq_fintype_card, Fin.prod_univ_two]
  change (q^2 - q^0) * (q^2 - q^1) / (q-1) = q * (q+1) * (q-1)
  apply Nat.div_eq_of_eq_mul_left (Nat.sub_pos_of_lt hq)
  have e : q ^ 2 - q = q * (q - 1) := by rw [Nat.mul_sub, mul_one, sq]
  rw [pow_zero, pow_one, e, show q ^ 2 - 1 = (q+1)*(q-1) by simpa using Nat.sq_sub_sq q 1]
  ac_rfl

/-- Every odd divisor of the order of SL₂ survives the central quotient. -/
theorem dvd_psl_of_dvd_sl_coprime {m : ℕ} (cop : m.Coprime 2)
    (d : m ∣ Nat.card SL(2, F)) : m ∣ Nat.card PSL(2, F) := by
  have z : IsPGroup 2 (center SL(2, F)) := by
    intro x
    refine ⟨1, ?_⟩
    obtain ⟨a, ha, eq⟩ := (Matrix.SpecialLinearGroup.mem_center_iff (A := (x : SL(2,F)))).mp x.2
    rw [Fintype.card_fin] at ha
    apply Subtype.ext
    apply Subtype.ext
    change ((x : SL(2,F)) ^ (2^1)).val = ((1 : SL(2,F))).val
    rw [pow_one, Matrix.SpecialLinearGroup.coe_pow, ← eq, ← map_pow, ha, map_one,
      Matrix.SpecialLinearGroup.coe_one]
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  obtain ⟨n, e⟩ := z.exists_card_eq
  rw [card_eq_card_quotient_mul_card_subgroup (center SL(2,F)), e] at d
  exact (cop.pow_right n).dvd_of_dvd_mul_right d

/-- An odd prime dividing the order of SL₂ survives the central quotient. -/
theorem dvd_psl_of_dvd_sl {p : ℕ} (hp : p.Prime) (odd : p ≠ 2)
    (d : p ∣ Nat.card SL(2, F)) : p ∣ Nat.card PSL(2, F) :=
  dvd_psl_of_dvd_sl_coprime (hp.coprime_iff_not_dvd.mpr fun h =>
    odd ((Nat.dvd_prime Nat.prime_two).mp h |>.resolve_left hp.ne_one)) d

/-- PSL₂ is perfect for every finite field of order at least four. -/
theorem perfect (hF : 4 ≤ Nat.card F) : _root_.commutator PSL(2,F) = ⊤ := by
  exact SL2Simple.PSL_commutator_eq_top (by
    obtain ⟨x,hx⟩ : IsCyclic Fˣ := inferInstance
    refine ⟨x, Units.ne_zero x, fun h => ?_⟩
    rw [Nat.card_eq_card_units_add_one F, ← orderOf_eq_card_of_forall_mem_zpowers hx] at hF
    have := orderOf_le_of_pow_eq_one (by decide : 0 < 2)
      (show x ^ 2 = 1 from Units.ext (by simpa using h))
    omega)

/-- PSL₂ is nonabelian in the simple range. -/
theorem nonabelian (hF : 4 ≤ Nat.card F) : ¬ IsMulCommutative PSL(2,F) := by
  have : IsSimpleGroup PSL(2,F) := Matrix.ProjectiveSpecialLinearGroup.rank_two_simple hF
  intro h
  exact top_ne_bot ((perfect hF).symm.trans ((commutator_eq_bot_iff _).mpr h))

/-- A proper subgroup of PSL₂ is required whenever the subgroup is
solvable and the field has at least four elements. -/
theorem proper_of_solvable (hF : 4 ≤ Nat.card F) (J : Subgroup PSL(2,F))
    (sol : Group.IsSolvable J) : J ≠ ⊤ := by
  rintro rfl
  have solv : Group.IsSolvable PSL(2,F) :=
    Group.isSolvable_of_surjective (f := (Subgroup.topEquiv : _ ≃* PSL(2,F)).toMonoidHom)
      Subgroup.topEquiv.surjective
  have lt := Group.isSolvable_iff_commutator_lt.mp solv ⊤ top_ne_bot
  exact lt.ne (perfect hF)

omit [Finite F] in
/-- The action on the cosets of a proper subgroup detects every
nonidentity element. -/
theorem moves_coset (hF : 4 ≤ Nat.card F) (J : Subgroup PSL(2,F)) (proper : J ≠ ⊤)
    {g : PSL(2,F)} (ng : g ≠ 1) : ∃ x : PSL(2,F) ⧸ J, g • x ≠ x := by
  have : IsSimpleGroup PSL(2,F) := Matrix.ProjectiveSpecialLinearGroup.rank_two_simple hF
  have core : J.normalCore = ⊥ :=
    (Normal.eq_bot_or_eq_top _).resolve_right fun e =>
      proper (top_unique (e.ge.trans J.normalCore_le))
  by_contra! fix
  have h : g ∈ J.normalCore := by
    rw [J.normalCore_eq_ker, MonoidHom.mem_ker]
    exact Equiv.Perm.ext fix
  exact ng ((show g ∈ (⊥ : Subgroup PSL(2,F)) from core ▸ h))

end CatLib.PSL2Prime
