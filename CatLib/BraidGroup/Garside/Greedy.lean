/-
Copyright 2026 Anthropic PBC. Apache-2.0.
Adapted for CatLib from quantum-topology 4934c65, Braid/ClassicalGarside, Garside/GreedyNormalForm/Proofs.
-/
module

public import CatLib.GroupTheory.Garside
public import CatLib.BraidGroup.Garside.Invariants
public import CatLib.BraidGroup.Garside.Lattice
public import CatLib.BraidGroup.Garside.Summit
public import CatLib.BraidGroup.Garside.NormalForm

@[expose] public section

/-
Values of the Garside notions for the classical structure of the braid group.
-/

/-!
# The left-greedy normal form of a positive braid

The submonoid of positive braids on `m + 1` strands is a Garside braid system
(`CatLib.ArtinBraid.garsideSystem_positive`). This file translates its left-greedy normal form
(`Garside.Perm.GarsideSystem.existsUnique_greedy`) into the notions of `CatLib.GroupTheory.Garside`
for the braid group with the Artin generators and the Garside element:

* `CatLib.ArtinBraid.coe_mem_simples_iff`: a positive braid is a simple element exactly when it is a left
  divisor of the fundamental element among positive braids;
* `CatLib.ArtinBraid.positiveLength_coe`: the positive word length of a positive braid is its exponent sum;
* `CatLib.ArtinBraid.existsUnique_greedy_of_mem`: a positive braid has exactly one shortest factorisation
  into simple elements in which every factor but the last is a longest possible first factor
  of the product of the factors from it onwards.
-/

open CatLib.Garside.Perm

namespace CatLib.ArtinBraid

/-- The exponent sum of a product of Artin generators is the number of factors. -/
theorem toAdd_writhe_list_prod {n : ℕ} (l : List (GroupOn n))
    (hl : ∀ y ∈ l, y ∈ Set.range (GroupOn.σ : Fin (n - 1) → GroupOn n)) :
    Multiplicative.toAdd (writhe n l.prod) = l.length := by
  induction l with
  | nil => simp
  | cons y l ih =>
    obtain ⟨i, rfl⟩ := hl y List.mem_cons_self
    rw [List.prod_cons, GroupOn.toAdd_writhe_mul, GroupOn.toAdd_writhe_σ,
      ih (fun z hz => hl z (List.mem_cons_of_mem _ hz)), List.length_cons]
    push_cast
    ring

variable (m : ℕ)

/-- A positive braid is a simple element for the Artin generators and the Garside element
exactly when it is a left divisor, among positive braids, of the fundamental element. -/
theorem coe_mem_simples_iff (x : positiveSubmonoid (m + 1)) :
    (x : GroupOn (m + 1)) ∈
        Garside.simples (Set.range (GroupOn.σ (n := m + 1))) (garside (m + 1)) ↔
      x ∣ fundamental (posGen m) := by
  constructor
  · rintro ⟨-, h⟩
    refine ⟨⟨_, h⟩, Subtype.ext ?_⟩
    rw [Submonoid.coe_mul, fundamental_posGen, mul_inv_cancel_left]
  · rintro ⟨c, hc⟩
    refine ⟨x.2, ?_⟩
    have h1 := congrArg Subtype.val hc
    rw [fundamental_posGen, Submonoid.coe_mul] at h1
    rw [h1, inv_mul_cancel_left]
    exact c.2

/-- Every entry of a list of positive braids is a simple element exactly when every entry is a
left divisor of the fundamental element. -/
theorem forall_mem_simples_iff (l : List (positiveSubmonoid (m + 1))) :
    (∀ A ∈ l.map Subtype.val,
        A ∈ Garside.simples (Set.range (GroupOn.σ (n := m + 1))) (garside (m + 1))) ↔
      ∀ x ∈ l, x ∣ fundamental (posGen m) := by
  constructor
  · intro h x hx
    exact (coe_mem_simples_iff m x).1 (h _ (List.mem_map_of_mem hx))
  · intro h A hA
    obtain ⟨x, hx, rfl⟩ := List.mem_map.1 hA
    exact (coe_mem_simples_iff m x).2 (h x hx)

/-- The positive word length of a positive braid in the Artin generators is its exponent
sum. -/
theorem positiveLength_coe (x : positiveSubmonoid (m + 1)) :
    Garside.positiveLength (Set.range (GroupOn.σ (n := m + 1))) (x : GroupOn (m + 1)) =
      posLen m x := by
  have hset : {k : ℕ | ∃ l : List (GroupOn (m + 1)), l.length = k ∧
      (∀ y ∈ l, y ∈ Set.range (GroupOn.σ (n := m + 1))) ∧ l.prod = x} = {posLen m x} := by
    ext k
    constructor
    · rintro ⟨l, rfl, hl, hp⟩
      have h1 := toAdd_writhe_list_prod l hl
      rw [hp] at h1
      change l.length = posLen m x
      unfold posLen
      rw [h1, Int.toNat_natCast]
    · intro hk
      obtain ⟨w, hw⟩ := mem_positiveSubmonoid_iff_exists_list.1 x.2
      refine ⟨w.map GroupOn.σ, ?_, ?_, hw.symm⟩
      · rw [Set.mem_singleton_iff.1 hk, List.length_map]
        unfold posLen
        rw [hw, toAdd_writhe_prod_map_σ, Int.toNat_natCast]
      · intro y hy
        obtain ⟨i, -, rfl⟩ := List.mem_map.1 hy
        exact Set.mem_range_self i
  unfold Garside.positiveLength
  rw [hset, csInf_singleton]

/-- **Left-greedy normal form of a positive braid.** A positive braid is the product of exactly
one list of simple elements (for the Artin generators and the Garside element) that has the
least possible number of entries and in which every entry but the last is at least as long as
the first entry of any list of simple elements whose product is the product of the entries from
it onwards. -/
theorem existsUnique_greedy_of_mem {P : GroupOn (m + 1)} (hP : P ∈ positiveSubmonoid (m + 1)) :
    ∃! l : List (GroupOn (m + 1)),
      (∀ A ∈ l,
          A ∈ Garside.simples (Set.range (GroupOn.σ (n := m + 1))) (garside (m + 1))) ∧
        l.prod = P ∧
        (∀ l' : List (GroupOn (m + 1)),
          (∀ A ∈ l',
              A ∈ Garside.simples (Set.range (GroupOn.σ (n := m + 1))) (garside (m + 1))) →
            l'.prod = P → l.length ≤ l'.length) ∧
        ∀ (l₁ l₂ : List (GroupOn (m + 1))) (A Q : GroupOn (m + 1))
          (l' : List (GroupOn (m + 1))),
          l = l₁ ++ A :: l₂ → l₂ ≠ [] →
            (∀ B ∈ Q :: l',
                B ∈ Garside.simples (Set.range (GroupOn.σ (n := m + 1))) (garside (m + 1))) →
              (Q :: l').prod = (A :: l₂).prod →
                Garside.positiveLength (Set.range (GroupOn.σ (n := m + 1))) Q ≤
                  Garside.positiveLength (Set.range (GroupOn.σ (n := m + 1))) A := by
  obtain ⟨L, ⟨hL1, hL2, hL3, hL4⟩, hLu⟩ :=
    (garsideSystem_positive m).existsUnique_greedy (⟨P, hP⟩ : positiveSubmonoid (m + 1))
  have hprod : ∀ l : List (positiveSubmonoid (m + 1)),
      (l.map Subtype.val).prod = ((l.prod : positiveSubmonoid (m + 1)) : GroupOn (m + 1)) :=
    fun l => (Submonoid.coe_list_prod _ l).symm
  refine ⟨L.map Subtype.val, ⟨(forall_mem_simples_iff m L).2 hL1, ?_, ?_, ?_⟩, ?_⟩
  · rw [hprod, hL2]
  · intro l' hl' hp
    lift l' to List (positiveSubmonoid (m + 1)) using fun A hA => (hl' A hA).1
    rw [List.length_map, List.length_map]
    exact hL3 l' ((forall_mem_simples_iff m l').1 hl') (Subtype.ext (by rw [← hprod, hp]))
  · intro l₁ l₂ A Q l' hsplit hne hQ hp
    obtain ⟨k₁, k, rfl, rfl, hk⟩ := List.map_eq_append_iff.1 hsplit
    obtain ⟨a, k₂, rfl, rfl, rfl⟩ := List.map_eq_cons_iff.1 hk
    obtain ⟨ql, hql⟩ : ∃ ql : List (positiveSubmonoid (m + 1)),
        ql.map Subtype.val = Q :: l' := by
      lift Q :: l' to List (positiveSubmonoid (m + 1)) using fun A hA => (hQ A hA).1 with ql
      exact ⟨ql, rfl⟩
    obtain ⟨q, l'', rfl, rfl, rfl⟩ := List.map_eq_cons_iff.1 hql
    rw [positiveLength_coe, positiveLength_coe]
    refine hL4 k₁ k₂ a q l'' rfl (fun h => hne (by rw [h, List.map_nil]))
      ((forall_mem_simples_iff m (q :: l'')).1 hQ) (Subtype.ext ?_)
    rw [← hprod, ← hprod]
    exact hp
  · rintro l ⟨hl1, hl2, hl3, hl4⟩
    lift l to List (positiveSubmonoid (m + 1)) using fun A hA => (hl1 A hA).1
    congr 1
    refine hLu l ⟨(forall_mem_simples_iff m l).1 hl1, Subtype.ext (by rw [← hprod, hl2]), ?_, ?_⟩
    · intro l' hl' hp
      have h1 := hl3 (l'.map Subtype.val) ((forall_mem_simples_iff m l').2 hl')
        (by rw [hprod, hp])
      rwa [List.length_map, List.length_map] at h1
    · intro l₁ l₂ A q l' hsplit hne hq hp
      have h1 := hl4 (l₁.map Subtype.val) (l₂.map Subtype.val) A q (l'.map Subtype.val)
        (by rw [hsplit, List.map_append, List.map_cons])
        (fun h => hne (List.map_eq_nil_iff.1 h))
        ((forall_mem_simples_iff m (q :: l')).2 hq)
        (by
          have h2 := congrArg Subtype.val hp
          rw [← hprod, ← hprod] at h2
          exact h2)
      rwa [positiveLength_coe, positiveLength_coe] at h1

end CatLib.ArtinBraid

/-!
# Proof of the uniqueness and left-greedy property of Thurston's normal form

The positive part `P` of a braid is a positive braid because the infimum is attained
(`Garside.Summit.Hyp.inf_mem` for `CatLib.ArtinBraid.summitHyp`), the infimum is the greatest exponent with
a positive quotient (`Garside.Summit.Hyp.le_inf_iff`), and so `Δ` does not divide `P` on the
left. The positive braids form a Garside braid system (`CatLib.ArtinBraid.garsideSystem_positive`), in
which every element has exactly one left-greedy normal form
(`Garside.Perm.GarsideSystem.existsUnique_greedy`); `CatLib.ArtinBraid.existsUnique_greedy_of_mem`
restates this for lists of simple elements of the braid group.
-/

namespace CatLib.ArtinBraid

/-- Uniqueness and left-greedy property of Thurston's normal form: the positive part of a braid
is a positive braid that `Δ` does not divide on the left, the infimum being the greatest
exponent with a positive quotient, and it is the product of exactly one list of permutation
braids that is as short as possible and in which every factor but the last is a longest
possible first factor of the product of the factors from it onwards.

Route: the positive part is a positive braid since the infimum is attained: every braid is a
power of `Δ` times a positive braid and the exponent sum bounds the power
(`Garside.Summit.Hyp.inf_mem`, applied to `CatLib.ArtinBraid.summitHyp`). The infimum is the greatest
exponent with a positive quotient (`Garside.Summit.Hyp.le_inf_iff`); were the positive part
`Δ * Q` with `Q` positive, the infimum plus one would be such an exponent, so `Δ` does not
divide the positive part on the left. Garside's theorem, that the positive braids are left
cancellative with least common right multiples, is `CatLib.ArtinBraid.garsideSystem_positive`; the
permutation braids are the left divisors of `Δ`
(`CatLib.ArtinBraid.coe_mem_simples_iff`, `Garside.Perm.BraidSystem.dvd_fundamental_iff`) and the length
of a positive braid is its exponent sum (`CatLib.ArtinBraid.positiveLength_coe`). The first factor of the
normal form is the greatest common left divisor of the braid and `Δ`
(`Garside.Perm.GarsideSystem.exists_gcd`), which is not trivial
(`Garside.Perm.BraidSystem.gcd_fundamental_ne_one`); this gives existence
(`Garside.Perm.GarsideSystem.exists_isNormal`) and uniqueness
(`Garside.Perm.GarsideSystem.IsNormal.unique`) of the list in which every factor is the
greatest permutation braid dividing the product from it onwards. The lemma of ElRifai and
Morton that a permutation braid dividing `a * b` divides `a` times the first factor of `b`
(`Garside.Perm.GarsideSystem.dvd_mul_gcd`), together with the fact that a right factor of a
permutation braid is a permutation braid
(`Garside.Perm.BraidSystem.dvd_fundamental_of_mul_dvd`), shows that multiplying by a
permutation braid lengthens the normal form by at most one factor
(`Garside.Perm.GarsideSystem.mul_simple`), so that the normal form is a shortest factorisation
(`Garside.Perm.GarsideSystem.IsNormal.length_le`). Conversely a shortest factorisation whose
factors are longest first factors is the normal form
(`Garside.Perm.GarsideSystem.isNormal_of_greedy`), and the two directions are assembled in
`Garside.Perm.GarsideSystem.existsUnique_greedy` and `CatLib.ArtinBraid.existsUnique_greedy_of_mem`.
Departure: the sources build the factors by choosing a permutation braid of greatest length at
each step and refer to Adyan, to Thurston and to ElRifai and Morton for uniqueness; here the
factor is defined as the greatest common left divisor with `Δ`, for which uniqueness is immediate,
and the property of having greatest length is derived from divisibility. -/
theorem existsUnique_greedy_normal_form (n : ℕ) (hn : 2 ≤ n) (W : GroupOn n) :
    (garside n ^ Garside.inf (Set.range GroupOn.σ) (garside n) W)⁻¹ * W ∈
        positiveSubmonoid n ∧
      (∀ j : ℤ, (garside n ^ j)⁻¹ * W ∈ positiveSubmonoid n →
        j ≤ Garside.inf (Set.range GroupOn.σ) (garside n) W) ∧
      (∀ Q ∈ positiveSubmonoid n,
        (garside n ^ Garside.inf (Set.range GroupOn.σ) (garside n) W)⁻¹ * W ≠
          garside n * Q) ∧
      ∃! l : List (GroupOn n),
        (∀ A ∈ l, A ∈ Garside.simples (Set.range GroupOn.σ) (garside n)) ∧
          l.prod = (garside n ^ Garside.inf (Set.range GroupOn.σ) (garside n) W)⁻¹ * W ∧
          (∀ l' : List (GroupOn n),
            (∀ A ∈ l', A ∈ Garside.simples (Set.range GroupOn.σ) (garside n)) →
              l'.prod = (garside n ^ Garside.inf (Set.range GroupOn.σ) (garside n) W)⁻¹ * W →
                l.length ≤ l'.length) ∧
          ∀ (l₁ l₂ : List (GroupOn n)) (A Q : GroupOn n) (l' : List (GroupOn n)),
            l = l₁ ++ A :: l₂ → l₂ ≠ [] →
              (∀ B ∈ Q :: l', B ∈ Garside.simples (Set.range GroupOn.σ) (garside n)) →
                (Q :: l').prod = (A :: l₂).prod →
                  Garside.positiveLength (Set.range GroupOn.σ) Q ≤
                    Garside.positiveLength (Set.range GroupOn.σ) A := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  have h := summitHyp (m + 1) hn
  refine ⟨h.inf_mem W, fun j hj => h.le_inf_iff.2 hj, fun Q hQ hP => ?_,
    existsUnique_greedy_of_mem m (h.inf_mem W)⟩
  have hmem : (garside (m + 1) ^
      (Garside.inf (Set.range GroupOn.σ) (garside (m + 1)) W + 1))⁻¹ * W ∈
        Submonoid.closure (Set.range (GroupOn.σ : Fin (m + 1 - 1) → GroupOn (m + 1))) := by
    rw [zpow_add_one, mul_inv_rev, mul_assoc, hP, inv_mul_cancel_left]
    exact hQ
  have hle := h.le_inf_iff.2 hmem
  omega

end CatLib.ArtinBraid
