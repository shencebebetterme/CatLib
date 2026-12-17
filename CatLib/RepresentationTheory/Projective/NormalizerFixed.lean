/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-12 21:14:53 +08:00
-/
module

public import CatLib.GroupTheory.NormalizerComplement
public import CatLib.RepresentationTheory.Projective.MinimalRadical

/-! # Coprime actions in a minimal counterexample

At the normalizer step of Howlett–Isaacs §6, P already fixes the
center of K pointwise. Indeed, the part of the center moved by P is
normal in G. A minimal normal subgroup inside that part would consist
of fixed points, contradicting the coprime norm calculation.
-/

public section
namespace CatLib.IsCentralType.MinimalCounterexample
open Subgroup

variable {k G : Type*} [Field k] [IsAlgClosed k] [Group G] [Finite G]
    (m : MinimalCounterexample k G)

include m in
/-- Every nontrivial solvable normal subgroup contains a nonidentity
element centralized by the whole radical. -/
theorem exists_fixed (D : Subgroup G) [D.Normal] [Group.IsSolvable D] (ne : D ≠ ⊥) :
    ∃ x ∈ D, x ≠ 1 ∧ x ∈ centralizer (solvableRadical G : Set G) := by
  obtain ⟨A, p, normal, nz, sub, minimal, prime, ab, pow⟩ :=
    exists_minimal_normal_elementary D ne
  have : Fact p.Prime := ⟨prime⟩
  have pa : IsPGroup p A := fun x => ⟨1, by rw [pow_one, pow]⟩
  obtain ⟨x, nx⟩ := ne_bot_iff_exists_ne_one.mp nz
  exact ⟨x, sub x.property, fun e => nx (Subtype.ext e), le_centralizer_iff.mp
    (m.radical_eq_centralizer A nz minimal pa).le x.property⟩

variable {p : ℕ} [prime : Fact p.Prime] {K P : Subgroup G} [K.Normal]
    [(K ⊔ P).Normal] (cop : ¬ p ∣ Nat.card K) (pp : IsPGroup p P)
    (le : P ≤ solvableRadical G)

include m cop pp le

omit [K.Normal] in
/-- P fixes every normal subgroup of G lying in the center of K. -/
theorem centralizes_central_subgroup (A : Subgroup G) [A.Normal] (sub : A ≤ K)
    (cent : A ≤ centralizer (K : Set G)) : P ≤ centralizer (A : Set G) := by
  have ab : IsMulCommutative A :=
    le_centralizer_iff_isMulCommutative.mp (sub.trans (le_centralizer_iff.mp cent))
  have eq : ⁅K ⊔ P, A⁆ = ⁅P, A⁆ := by
    rw [commutator_sup_right, commutator_eq_bot_iff_le_centralizer.mpr
      (le_centralizer_iff.mp cent), bot_sup_eq]
  have normal : (⁅P, A⁆ : Subgroup G).Normal := by rw [← eq]; infer_instance
  have bound : ⁅P, A⁆ ≤ K := (commutator_le_right P A).trans sub
  have solv : Group.IsSolvable (⁅P, A⁆ : Subgroup G) :=
    Group.isSolvable_of_isSolvable_injective (inclusion_injective
      (show ⁅P, A⁆ ≤ A from commutator_le_right P A))
  apply commutator_eq_bot_iff_le_centralizer.mp
  by_contra ne
  obtain ⟨x, hx, nz, fixed⟩ := m.exists_fixed ⁅P, A⁆ ne
  have powers (y : G) (hy : y ∈ P) : ∃ j : ℕ, y ^ (p ^ j) ∈ A := by
    obtain ⟨j, e⟩ := pp ⟨y, hy⟩
    exact ⟨j, (show y ^ (p ^ j) = 1 from congrArg Subtype.val e) ▸ A.one_mem⟩
  have kill : x ^ Nat.card K = 1 := congrArg Subtype.val
    (pow_card_eq_one' (x := (⟨x, bound hx⟩ : K)))
  exact nz (coprime_fixed_commutator_eq_one prime.out powers
    (prime.out.coprime_iff_not_dvd.mpr cop) hx kill (centralizer_le le fixed))

/-- In particular the normalizer contains the center of K. -/
theorem center_le_fixed :
    K ⊓ centralizer (K : Set G) ≤ K ⊓ normalizer (P : Set G) := by
  rw [normalizer_inf_complement cop pp]
  exact le_inf inf_le_left (le_centralizer_iff.mp
    (m.centralizes_central_subgroup cop pp le _ inf_le_left inf_le_right))

end CatLib.IsCentralType.MinimalCounterexample