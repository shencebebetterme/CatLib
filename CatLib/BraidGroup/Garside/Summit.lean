/-
Copyright 2026 Anthropic PBC. Apache-2.0.
Adapted for CatLib from quantum-topology 4934c65, Braid/Summit, Garside/SuperSummit/Proofs.
-/
module

public import CatLib.BraidGroup.Garside.Lattice
public import CatLib.GroupTheory.Garside.Length

@[expose] public section

/-!
# The classical Garside structure of the braid group

The braid group on `n ≥ 2` strands with the Artin generators, the Garside element and the
exponent sum satisfies the hypotheses `Garside.Summit.Hyp` under which infimum, supremum,
canonical length and super summit sets are studied in `CatLib.GroupTheory.Garside.Bounds` and
`CatLib.GroupTheory.Garside.Length`.

* `CatLib.ArtinBraid.positiveSubmonoid_dvd_iff`: left divisibility of positive braids is the prefix
  relation of the braid group.
* `CatLib.ArtinBraid.summitHyp`: the hypotheses hold.
-/

namespace CatLib.ArtinBraid

variable {n : ℕ}

/-- For positive braids, left divisibility in the monoid of positive braids is the prefix
relation of the braid group. -/
theorem positiveSubmonoid_dvd_iff (a b : positiveSubmonoid n) :
    a ∣ b ↔ Garside.Summit.Le (Set.range (GroupOn.σ : Fin (n - 1) → GroupOn n))
      (a : GroupOn n) (b : GroupOn n) := by
  constructor
  · rintro ⟨c, rfl⟩
    change (a : GroupOn n)⁻¹ * ((a : GroupOn n) * (c : GroupOn n)) ∈ positiveSubmonoid n
    rw [inv_mul_cancel_left]
    exact c.2
  · intro h
    exact ⟨⟨(a : GroupOn n)⁻¹ * (b : GroupOn n), h⟩, Subtype.ext (by simp)⟩

/-- The braid group on `n ≥ 2` strands, with the Artin generators, the Garside element and the
exponent sum, satisfies the hypotheses of the theory of super summit sets. -/
theorem summitHyp (n : ℕ) (hn : 2 ≤ n) :
    Garside.Summit.Hyp (Set.range (GroupOn.σ : Fin (n - 1) → GroupOn n)) (garside n)
      (fun b => Multiplicative.toAdd (writhe n b)) where
  len_mul := GroupOn.toAdd_writhe_mul
  len_gen := by
    rintro _ ⟨i, rfl⟩
    exact GroupOn.toAdd_writhe_σ i
  nonempty := ⟨GroupOn.σ ⟨0, by omega⟩, Set.mem_range_self _⟩
  finite := Set.finite_range _
  gen := GroupOn.closure_range_σ n
  delta_mem := garside_mem_positiveSubmonoid n
  simple := by
    rintro _ ⟨i, rfl⟩
    obtain ⟨r, hr, h⟩ := exists_garside_eq_σ_mul i
    rw [h, inv_mul_cancel_left]
    exact hr
  conj := by
    rintro _ ⟨i, rfl⟩
    rw [mul_assoc, σ_mul_garside, inv_mul_cancel_left]
    exact Submonoid.subset_closure (Set.mem_range_self _)
  conj' := by
    rintro _ ⟨i, rfl⟩
    rw [garside_mul_σ, mul_inv_cancel_right]
    exact Submonoid.subset_closure (Set.mem_range_self _)
  lcm := by
    intro x hx y hy
    obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
    obtain ⟨l, hxl, hyl, hl⟩ := (garsideSystem_positive m).exists_lcm ⟨x, hx⟩ ⟨y, hy⟩
    refine ⟨l, (positiveSubmonoid_dvd_iff _ _).1 hxl, (positiveSubmonoid_dvd_iff _ _).1 hyl,
      fun z hxz hyz => ?_⟩
    have hz : z ∈ positiveSubmonoid (m + 1) := by
      have := Submonoid.mul_mem _ hx hxz
      rwa [mul_inv_cancel_left] at this
    exact (positiveSubmonoid_dvd_iff l ⟨z, hz⟩).1
      (hl ⟨z, hz⟩ ((positiveSubmonoid_dvd_iff _ _).2 hxz) ((positiveSubmonoid_dvd_iff _ _).2 hyz))

end CatLib.ArtinBraid

/-!
# Proof that the super summit set is finite and not empty

The braid group on `n ≥ 2` strands with the Artin generators, the half twist and the exponent
sum satisfies the hypotheses `Garside.Summit.Hyp` (`CatLib.ArtinBraid.summitHyp`), and the statement is
`Garside.Summit.Hyp.finite_isConj_le_inf` together with `Garside.Summit.Hyp.summit` for these
data.
-/

namespace CatLib.ArtinBraid

/-- Only finitely many conjugates of a braid have a greater infimum, the infimum is bounded
above on every conjugacy class of braids, some conjugate has at once the greatest infimum and the
least canonical length, and the super summit set consists of these conjugates and is finite and
not empty.

Route: the exponent sum is a class invariant that takes the value `1` on the generators and a
positive value on `Δ_n`, which bounds the infimum above and the supremum below on a conjugacy
class (`Garside.Summit.Hyp.inf_le_max_len`, `Garside.Summit.Hyp.exists_max_inf`,
`Garside.Summit.Hyp.exists_min_sup`); this is the argument of the survey. The same invariant
gives the first claim as in the survey (`Garside.Summit.Hyp.finite_isConj_le_inf`): a conjugate
of infimum at least `r` is a power of `Δ_n` with exponent in a bounded range times a positive
braid of bounded exponent sum (`Garside.Summit.Hyp.finite_len_le`). Garside's facts on
`Δ_n` enter through `CatLib.ArtinBraid.summitHyp`: conjugation by `Δ_n` permutes the generators
(`CatLib.ArtinBraid.σ_mul_garside`), every generator is a left divisor of `Δ_n`
(`CatLib.ArtinBraid.exists_garside_eq_σ_mul`), and two positive braids have a least common right multiple
(`CatLib.ArtinBraid.garsideSystem_positive`, from the cancellation theorem `Complemented.main` and the
embedding `CatLib.ArtinBraid.positiveEquiv`). They give that infimum and supremum are attained
(`Garside.Summit.Hyp.le_inf_iff`, `Garside.Summit.Hyp.sup_le_iff`) and that the canonical
length is the supremum minus the infimum (`Garside.Summit.Hyp.canonicalLength_eq`, from
`Garside.Summit.Hyp.exists_simple_le`, the rule for the head of a product). Finiteness holds
because the elements between two powers of `Δ_n` are products of a fixed power of `Δ_n` and
a positive braid of bounded exponent sum (`Garside.Summit.Hyp.finite_between`). Departure:
ElRifai and Morton reach a conjugate of greatest infimum and least supremum by repeated cycling
and decycling; here its existence is proved by a fixed point argument in the lattice of the
prefix order (`Garside.Summit.Hyp.exists_le_and_le`, `Garside.Summit.Hyp.exists_isConj_inf_sup`):
for the greatest infimum `I` and the least supremum `M` of the class, the maps
`c ↦ W * c * Δ ^ (-I)` and `c ↦ W * c * Δ ^ (-M)` are monotone and commute, and the greatest
`c` below a suitable bound with `c ≼ W * c * Δ ^ (-I)` also satisfies `W * c * Δ ^ (-M) ≼ c`,
so that `c⁻¹ * W * c` has infimum `I` and supremum `M`. The normal form is not used. -/
theorem superSummitSet_finite (n : ℕ) (hn : 2 ≤ n) (W : GroupOn n) :
    {V : GroupOn n | IsConj W V ∧
        Garside.inf (Set.range GroupOn.σ) (garside n) W <
          Garside.inf (Set.range GroupOn.σ) (garside n) V}.Finite ∧
      BddAbove {r : ℤ | ∃ V : GroupOn n, IsConj W V ∧
        Garside.inf (Set.range GroupOn.σ) (garside n) V = r} ∧
      (∃ V : GroupOn n, IsConj W V ∧
        (∀ V' : GroupOn n, IsConj W V' →
          Garside.inf (Set.range GroupOn.σ) (garside n) V' ≤
            Garside.inf (Set.range GroupOn.σ) (garside n) V) ∧
        ∀ V' : GroupOn n, IsConj W V' →
          Garside.canonicalLength (Set.range GroupOn.σ) (garside n) V ≤
            Garside.canonicalLength (Set.range GroupOn.σ) (garside n) V') ∧
      (∀ V : GroupOn n, V ∈ Garside.superSummitSet (Set.range GroupOn.σ) (garside n) W ↔
        IsConj W V ∧
          (∀ V' : GroupOn n, IsConj W V' →
            Garside.inf (Set.range GroupOn.σ) (garside n) V' ≤
              Garside.inf (Set.range GroupOn.σ) (garside n) V) ∧
          ∀ V' : GroupOn n, IsConj W V' →
            Garside.canonicalLength (Set.range GroupOn.σ) (garside n) V ≤
              Garside.canonicalLength (Set.range GroupOn.σ) (garside n) V') ∧
      (Garside.superSummitSet (Set.range GroupOn.σ) (garside n) W).Nonempty ∧
      (Garside.superSummitSet (Set.range GroupOn.σ) (garside n) W).Finite :=
  ⟨((summitHyp n hn).finite_isConj_le_inf W _).subset fun _ hV =>
      ⟨hV.1, Int.add_one_le_iff.2 hV.2⟩,
    (summitHyp n hn).summit W⟩

end CatLib.ArtinBraid
