/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 08:56:05 +08:00
-/
module

public import Mathlib.Algebra.Group.Subgroup.Pointwise
public import Mathlib.Algebra.Group.Subgroup.Finite
public import Mathlib.GroupTheory.GroupAction.ConjAct

/-! # Subgroup orbits ordered by containment up to an automorphism -/

@[expose] public section
namespace CatLib

open scoped Pointwise

/-- Subgroups of a group modulo the action of a group of automorphisms.
The acting group can be the conjugation group or the full automorphism group. -/
def SubgroupOrbit (Γ G : Type*) [Group Γ] [Group G] [MulDistribMulAction Γ G] :=
  MulAction.orbitRel.Quotient Γ (Subgroup G)

namespace SubgroupOrbit
variable {Γ G : Type*} [Group Γ] [Group G] [MulDistribMulAction Γ G]

def mk (Γ : Type*) [Group Γ] [MulDistribMulAction Γ G] (H : Subgroup G) :
    SubgroupOrbit Γ G :=
  Quotient.mk (MulAction.orbitRel Γ _) H

theorem mk_surjective : Function.Surjective (mk Γ (G := G)) :=
  Quotient.mk_surjective

theorem mk_eq_mk {H K : Subgroup G} :
    mk Γ H = mk Γ K ↔ ∃ a : Γ, a • K = H :=
  Quotient.eq

instance [Finite G] : Finite (SubgroupOrbit Γ G) := by
  let : Finite (Subgroup G) := Finite.of_injective (fun H : Subgroup G => (H : Set G))
    SetLike.coe_injective
  exact Finite.of_surjective (mk Γ) mk_surjective

private theorem step {H K L : Subgroup G} (p : ∃ a : Γ, H ≤ a • K)
    (q : ∃ a : Γ, K ≤ a • L) : ∃ a : Γ, H ≤ a • L := by
  obtain ⟨a,ha⟩ := p
  obtain ⟨b,hb⟩ := q
  exact ⟨a * b, ha.trans (by rw [mul_smul]; exact Subgroup.pointwise_smul_le_pointwise_smul_iff.mpr hb)⟩

instance : LE (SubgroupOrbit Γ G) where
  le := Quotient.lift₂ (fun H K : Subgroup G => ∃ a : Γ, H ≤ a • K) (by
    intro H K H' K' h k
    obtain ⟨a,ha⟩ := (show ∃ a : Γ, a • H' = H from h)
    obtain ⟨b,hb⟩ := (show ∃ b : Γ, b • K' = K from k)
    apply propext
    subst H K
    exact ⟨fun p => step ⟨a⁻¹, by rw [inv_smul_smul]⟩ (step p ⟨b, le_rfl⟩),
      fun p => step ⟨a, le_rfl⟩ (step p ⟨b⁻¹, by rw [inv_smul_smul]⟩)⟩)

theorem mk_le_mk {H K : Subgroup G} :
    mk Γ H ≤ mk Γ K ↔ ∃ a : Γ, H ≤ a • K := Iff.rfl

theorem card_smul (a : Γ) (H : Subgroup G) : Nat.card ↥(a • H) = Nat.card H :=
  Subgroup.card_map_of_injective (MulDistribMulAction.toMulEquiv G a).injective

instance [Finite G] : PartialOrder (SubgroupOrbit Γ G) where
  le_refl x := by
    obtain ⟨H,rfl⟩ := mk_surjective x
    exact mk_le_mk.mpr ⟨1,by rw [one_smul]⟩
  le_trans x y z := by
    obtain ⟨H,rfl⟩ := mk_surjective x
    obtain ⟨K,rfl⟩ := mk_surjective y
    obtain ⟨L,rfl⟩ := mk_surjective z
    exact step
  le_antisymm x y := by
    obtain ⟨H,rfl⟩ := mk_surjective x
    obtain ⟨K,rfl⟩ := mk_surjective y
    intro h k
    obtain ⟨a,ha⟩ := mk_le_mk.mp h
    obtain ⟨b,hb⟩ := mk_le_mk.mp k
    refine mk_eq_mk.mpr ⟨a,(Subgroup.eq_of_le_of_card_ge ha ?_).symm⟩
    rw [card_smul, ← card_smul b H]
    exact Nat.card_le_card_of_injective _ (Subgroup.inclusion_injective hb)

end SubgroupOrbit

/-- The subgroup conjugacy classes of a group. -/
abbrev SubgroupConjugacyClass (G : Type*) [Group G] := SubgroupOrbit (ConjAct G) G

end CatLib
