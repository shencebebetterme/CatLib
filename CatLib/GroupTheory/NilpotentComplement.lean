/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-12 21:12:31 +08:00
-/
module

public import CatLib.GroupTheory.CentralPrimeKernel
public import Mathlib.GroupTheory.Nilpotent

/-! # A nilpotent normal p-complement in a nonnilpotent extension

In Howlett–Isaacs, *On groups of central type*, Theorem 6.1, one takes
a normal subgroup M above the Fitting subgroup F with M/F a p-group.
The characteristic Hall p′-subgroup of F is a normal p-complement in M.
A Sylow p-subgroup cannot be normal since otherwise the two factors
commute and their product is nilpotent.
-/

public section
namespace CatLib

open Subgroup

variable {G : Type*} [Group G] {p : ℕ} [prime : Fact p.Prime]

/-- Two complementary normal nilpotent subgroups have nilpotent product. -/
theorem nilpotent_of_normal_complements (K P : Subgroup G) [K.Normal] [P.Normal]
    [Group.IsNilpotent K] [Group.IsNilpotent P] (compl : IsComplement' K P) :
    Group.IsNilpotent G := by
  have comm : K ≤ centralizer (P : Set G) :=
    commutator_eq_bot_iff_le_centralizer.mp (commutator_eq_bot_of_disjoint compl.disjoint)
  let f : K × P →* G :=
    { toFun := fun x => (x.1 : G) * x.2
      map_one' := one_mul _
      map_mul' := by
        rintro ⟨a,b⟩ ⟨c,d⟩
        change ((a : G) * c) * ((b : G) * d) = (a * (b : G)) * ((c : G) * d)
        rw [mul_assoc, ← mul_assoc (c : G), ← mem_centralizer_iff.mp (comm c.property) b b.property,
          mul_assoc, mul_assoc] }
  exact Group.nilpotent_of_surjective f compl.2

variable [Finite G]

/-- A finite nilpotent group has a characteristic Hall p′-subgroup. -/
theorem exists_characteristic_p_complement (G : Type*) [Group G] [Finite G]
    [Group.IsNilpotent G] (p : ℕ) [Fact p.Prime] :
    ∃ K : Subgroup G, K.Characteristic ∧ (¬ p ∣ Nat.card K) ∧ ∃ a : ℕ, K.index = p^a := by
  obtain ⟨Q⟩ := Sylow.nonempty (p := p) (G := G)
  obtain ⟨K, index, _⟩ := Group.IsNilpotent.exists_normal_index_eq_of_dvd_card
    Q.1.card_subgroup_dvd_card
  have size : Nat.card K = Q.1.index := by
    apply Nat.eq_of_mul_eq_mul_right (Nat.card_pos (α := Q))
    rw [Q.1.index_mul_card, ← index, K.card_mul_index]
  have cop : ¬ p ∣ Nat.card K := size.symm ▸ Q.not_dvd_index
  obtain ⟨a, ha⟩ := IsPGroup.iff_card.mp Q.2
  have pg : IsPGroup p (G ⧸ K) := IsPGroup.iff_card.mpr ⟨a, index.trans ha⟩
  refine ⟨K, ?_, cop, a, index.trans ha⟩
  have h := characteristic_ker_of_pgroup (QuotientGroup.mk' K) pg
    (by rw [QuotientGroup.ker_mk']; exact cop)
  rwa [QuotientGroup.ker_mk'] at h

/-- A normal p′-subgroup of p-power index complements every Sylow
p-subgroup. -/
theorem complementary_sylow (K : Subgroup G) [K.Normal] (cop : ¬ p ∣ Nat.card K)
    {a : ℕ} (idx : K.index = p^a) (P : Sylow p G) : IsComplement' K P.1 := by
  have top : K ⊔ P.1 = ⊤ := by
    apply index_eq_one.mp
    exact Nat.eq_one_of_dvd_coprimes
      ((prime.out.coprime_iff_not_dvd.mpr P.not_dvd_index).pow_left a)
      ((index_dvd_of_le le_sup_left).trans (dvd_of_eq idx)) (index_dvd_of_le le_sup_right)
  apply isComplement'_of_disjoint_and_mul_eq_univ
  · obtain ⟨b, hb⟩ := IsPGroup.iff_card.mp P.2
    exact disjoint_of_coprime_natCard (hb.symm ▸
      prime.out.coprime_pow_of_not_dvd cop)
  · rw [← normal_mul, top, coe_top]

/-- The normal nilpotent complement and a nonnormal p-subgroup in
Howlett–Isaacs 6.1. The nilpotent subgroup F need only have p-power
index in M. -/
theorem exists_normal_nilpotent_complement (M F : Subgroup G) [M.Normal] [F.Normal]
    (le : F ≤ M) [Group.IsNilpotent F] (nn : ¬ Group.IsNilpotent M)
    {n : ℕ} (order : Nat.card M = p^n * Nat.card F) :
    ∃ K P : Subgroup G, K.Normal ∧ Group.IsNilpotent K ∧ (¬ p ∣ Nat.card K) ∧
      IsPGroup p P ∧ K ⊔ P = M ∧ ¬ P.Normal := by
  obtain ⟨L, _, cop, a, idx⟩ := exists_characteristic_p_complement F p
  let K := L.map (inclusion le)
  have mapped : K.map M.subtype = L.map F.subtype := by
    unfold K
    rw [map_map]
    rfl
  let : (K.map M.subtype).Normal := mapped.symm ▸ inferInstanceAs (L.map F.subtype).Normal
  let : K.Normal := Normal.of_map_subtype inferInstance
  let : Group.IsNilpotent K :=
    Group.nilpotent_of_mulEquiv (L.equivMapOfInjective _ (inclusion_injective le))
  have size : Nat.card K = Nat.card L :=
    (Nat.card_congr (L.equivMapOfInjective _ (inclusion_injective le)).toEquiv).symm
  have index : K.index = p^(n+a) := by
    apply Nat.eq_of_mul_eq_mul_right (Nat.card_pos (α := K))
    rw [K.index_mul_card, order, size, pow_add, ← idx, mul_assoc, L.index_mul_card]
  obtain ⟨P⟩ := Sylow.nonempty (p := p) (G := M)
  have compl := complementary_sylow K (size.symm ▸ cop) index P
  refine ⟨K.map M.subtype, P.1.map M.subtype, inferInstance,
    Group.nilpotent_of_mulEquiv (K.equivMapOfInjective _ M.subtype_injective),
    fun h => cop (h.trans ((K.card_map_dvd M.subtype).trans (dvd_of_eq size))),
    P.2.map M.subtype, ?_, ?_⟩
  · rw [← Subgroup.map_sup, compl.sup_eq_top, ← MonoidHom.range_eq_map, range_subtype]
  · intro normal
    let : P.1.Normal := Normal.of_map_subtype normal
    let := P.2.isNilpotent
    exact nn (nilpotent_of_normal_complements K P.1 compl)

end CatLib
