/-
Copyright 2026 Anthropic PBC. Apache-2.0.
Adapted for CatLib from quantum-topology 4934c65, Braid/BandWord, Braid/WordProblem, Garside/Computable, Garside/ConjugacyProblem/Proofs.
-/
module

public import CatLib.BraidGroup.Conjugacy
public import CatLib.BraidGroup.Band.NormalForm
public import Mathlib.Computability.Halting

@[expose] public section

/-!
# Words in the band generators

A word in the band generators of the braid group and their inverses represents a braid, the
product of its letters. Such words are the inputs of the algorithms for the word problem and
for the conjugacy problem that work with the band generators.

## Main definitions

* `CatLib.ArtinBraid.bandMk n`: the braid represented by a word in the band generators and their inverses.

The braid represented by a word in the Artin generators is `CatLib.ArtinBraid.GroupOn.mk`.
-/

namespace CatLib.ArtinBraid

/-- The braid represented by a word in the band generators and their inverses, as a
homomorphism from the free group on the pairs of strands: the one that sends the letter
`(t, s)` to the band generator of the strands `t` and `s`. A word given by its list of letters
`w : List ((Fin n × Fin n) × Bool)`, where the flag `true` marks a generator and `false` the
inverse of one, represents the braid `bandMk n (FreeGroup.mk w)`, the product of its letters
from left to right.

See more: birman-brendle-braids-survey p.60
See more: birman-brendle-braids-survey p.4
Convention: a letter `(t, t)`, outside the source's range, stands for the trivial braid; `(t, s)` and `(s, t)` both stand for `band t s`, the source's σ_{s+1,t+1} = σ_{t+1,s+1} (strands are numbered from 0); a word is taken up to free reduction, as an element of the free group on the pairs of strands. -/
def bandMk (n : ℕ) : FreeGroup (Fin n × Fin n) →* GroupOn n :=
  FreeGroup.lift (Function.uncurry band)

end CatLib.ArtinBraid

namespace CatLib.ArtinBraid

/-- **The word problem for band words is decidable**: equality of the braids represented by
two words in the band generators and their inverses is a primitive recursive predicate. -/
theorem primrecPred_bandWord_eq (n : ℕ) :
    PrimrecPred fun p : List ((Fin n × Fin n) × Bool) × List ((Fin n × Fin n) × Bool) =>
      FreeGroup.lift (fun x : Fin n × Fin n => band x.1 x.2) (FreeGroup.mk p.1) =
        FreeGroup.lift (fun x : Fin n × Fin n => band x.1 x.2) (FreeGroup.mk p.2) :=
  primrecPred_lift_mk_eq _

end CatLib.ArtinBraid

section

/-!
## Computing with band words in the dual Garside structure of the braid group

A word `w : List ((Fin n × Fin n) × Bool)` in the band generators and their inverses, where the
letter `((t, s), true)` stands for `CatLib.ArtinBraid.band t s` and `((t, s), false)` for its inverse,
represents the braid `FreeGroup.lift (fun x => CatLib.ArtinBraid.band x.1 x.2) (FreeGroup.mk w)`. All pairs
of strands are allowed as letters; the band generator is symmetric in its two strands, and the
letters `(t, t)` stand for the trivial braid.

For `n ≥ 2` the notions of the dual Garside structure of Birman, Ko and Lee are primitive
recursive on band words, because the word problem is (`CatLib.ArtinBraid.primrecPred_bandWord_eq`) and the
structure satisfies `Garside.Summit.Hyp` (`CatLib.ArtinBraid.dualSummitHyp`):

* `CatLib.ArtinBraid.primrec_bandWord_inf`, `CatLib.ArtinBraid.primrec_bandWord_sup`: infimum and supremum with respect
  to `δ`;
* `CatLib.ArtinBraid.exists_primrec_bandWord_cycling`, `CatLib.ArtinBraid.exists_primrec_bandWord_decycling`: primitive
  recursive functions on band words compute the cycling and the decycling;
* `CatLib.ArtinBraid.primrecPred_bandWord_isConj`, `CatLib.ArtinBraid.computablePred_bandWord_conj`: the conjugacy
  problem for band words is primitive recursive, in particular decidable.
-/

namespace CatLib.ArtinBraid

open Garside Garside.Summit

variable {n : ℕ}

/-- Every band generator is the value of a letter, a pair of strands. -/
theorem bandGenerators_subset_range (n : ℕ) :
    bandGenerators n ⊆ Set.range fun i : Fin n × Fin n =>
      FreeGroup.lift (fun x : Fin n × Fin n => band x.1 x.2) (FreeGroup.of i) := by
  rintro _ ⟨t, s, -, rfl⟩
  exact ⟨(t, s), FreeGroup.lift_apply_of⟩

/-- The infimum of the braid of a band word, with respect to the band generators and `δ`, is a
primitive recursive function of the word. -/
theorem primrec_bandWord_inf (hn : 2 ≤ n) :
    Primrec fun w : List ((Fin n × Fin n) × Bool) =>
      Garside.inf (bandGenerators n) (dualGarside n)
        (FreeGroup.lift (fun x : Fin n × Fin n => band x.1 x.2) (FreeGroup.mk w)) :=
  primrec_inf (dualSummitHyp n hn) (bandGenerators_subset_range n) (primrecPred_bandWord_eq n)

/-- The supremum of the braid of a band word, with respect to the band generators and `δ`, is a
primitive recursive function of the word. -/
theorem primrec_bandWord_sup (hn : 2 ≤ n) :
    Primrec fun w : List ((Fin n × Fin n) × Bool) =>
      Garside.sup (bandGenerators n) (dualGarside n)
        (FreeGroup.lift (fun x : Fin n × Fin n => band x.1 x.2) (FreeGroup.mk w)) :=
  primrec_sup (dualSummitHyp n hn) (bandGenerators_subset_range n) (primrecPred_bandWord_eq n)

/-- A primitive recursive function on band words computes the cycling of the dual Garside
structure. -/
theorem exists_primrec_bandWord_cycling (hn : 2 ≤ n) :
    ∃ c : List ((Fin n × Fin n) × Bool) → List ((Fin n × Fin n) × Bool), Primrec c ∧
      ∀ w, IsCyclingStep (bandGenerators n) (dualGarside n)
        (FreeGroup.lift (fun x : Fin n × Fin n => band x.1 x.2) (FreeGroup.mk w))
        (FreeGroup.lift (fun x : Fin n × Fin n => band x.1 x.2) (FreeGroup.mk (c w))) :=
  exists_primrec_cycling (dualSummitHyp n hn) (bandGenerators_subset_range n)
    (primrecPred_bandWord_eq n)

/-- A primitive recursive function on band words computes the decycling of the dual Garside
structure. -/
theorem exists_primrec_bandWord_decycling (hn : 2 ≤ n) :
    ∃ c : List ((Fin n × Fin n) × Bool) → List ((Fin n × Fin n) × Bool), Primrec c ∧
      ∀ w, IsDecyclingStep (bandGenerators n) (dualGarside n)
        (FreeGroup.lift (fun x : Fin n × Fin n => band x.1 x.2) (FreeGroup.mk w))
        (FreeGroup.lift (fun x : Fin n × Fin n => band x.1 x.2) (FreeGroup.mk (c w))) :=
  exists_primrec_decycling (dualSummitHyp n hn) (bandGenerators_subset_range n)
    (primrecPred_bandWord_eq n)

/-- **The conjugacy problem for band words is primitive recursive**: whether the braids of two
band words are conjugate is a primitive recursive predicate. -/
theorem primrecPred_bandWord_isConj (hn : 2 ≤ n) :
    PrimrecPred fun p : List ((Fin n × Fin n) × Bool) × List ((Fin n × Fin n) × Bool) =>
      IsConj (FreeGroup.lift (fun x : Fin n × Fin n => band x.1 x.2) (FreeGroup.mk p.1))
        (FreeGroup.lift (fun x : Fin n × Fin n => band x.1 x.2) (FreeGroup.mk p.2)) :=
  primrecPred_isConj (dualSummitHyp n hn) (bandGenerators_subset_range n)
    (primrecPred_bandWord_eq n)

/-- **The conjugacy problem for band words is decidable**: whether some braid `X` conjugates
the braid of one band word to the braid of another is a computable predicate. -/
theorem computablePred_bandWord_conj (hn : 2 ≤ n) :
    ComputablePred fun p : List ((Fin n × Fin n) × Bool) × List ((Fin n × Fin n) × Bool) =>
      ∃ X : GroupOn n,
        X⁻¹ * FreeGroup.lift (fun x : Fin n × Fin n => band x.1 x.2) (FreeGroup.mk p.1) * X =
          FreeGroup.lift (fun x : Fin n × Fin n => band x.1 x.2) (FreeGroup.mk p.2) :=
  (primrecPred_exists_conj (dualSummitHyp n hn) (bandGenerators_subset_range n)
    (primrecPred_bandWord_eq n)).computablePred

end CatLib.ArtinBraid

end

/-!
# Proof: the conjugacy problem of the braid groups through super summit sets

The band generators and the element `δ_n` satisfy the hypotheses `Garside.Summit.Hyp`
(`CatLib.ArtinBraid.dualSummitHyp`), so the general theory of cycling, decycling and super summit sets
applies, and the word problem for band words is primitive recursive
(`CatLib.ArtinBraid.primrecPred_bandWord_eq`), which makes the steps computable.
-/

namespace CatLib.ArtinBraid

open Garside Garside.Summit

/-- **Decidability of the conjugacy problem through super summit sets** (Birman, Ko and Lee,
Theorems 5.1 and 5.2 with the algorithm that follows them), proved.

Route: as in Birman, Ko and Lee, section 5, which transfers the argument of ElRifai and Morton to
the band generators. Cycling and decycling are read off the left-canonical form
(`Garside.Summit.Hyp.isCycling_iff_isCyclingStep`,
`Garside.Summit.Hyp.isDecycling_iff_isDecyclingStep`); iterated cycling and decycling repeat
because the braids between two powers of `δ` are finitely many
(`Garside.Summit.Hyp.exists_iterate_cycling_repeat`); a repeat of cycling shows that the infimum
is greatest and a repeat of decycling that the supremum is least
(`Garside.Summit.Hyp.iterate_mem_superSummitSet`); the super summit set is finite
(`Garside.Summit.Hyp.superSummitSet_finite`), is swept out from any of its elements by
conjugations with canonical factors, by its convexity
(`Garside.Summit.Hyp.superSummitSet_eq_sInter`), and is an invariant of the conjugacy class
(`Garside.isConj_iff_mem_superSummitSet`, `Garside.not_isConj_of_inf_ne_or_sup_ne`). The
decision procedure (`CatLib.ArtinBraid.computablePred_bandWord_conj`, which is even primitive recursive)
saturates a summit word of one braid under conjugation by a table of words of the canonical
factors, keeping the conjugates with the same infimum and supremum, and looks for a summit word
of the other braid in the list, as in the source. Departures: the hypotheses
`Garside.Summit.Hyp` for the band generators rest on the embedding of the monoid of positive
band words (`CatLib.ArtinBraid.dualSummitHyp`); the word problem is decided through the Artin generators and
the Dehornoy sign test (`CatLib.ArtinBraid.primrecPred_bandWord_eq`);
cycling, decycling, infimum and supremum are computed on words by bounded searches
through greatest lower bounds (`CatLib.ArtinBraid.exists_primrec_bandWord_cycling`,
`CatLib.ArtinBraid.exists_primrec_bandWord_decycling`, `CatLib.ArtinBraid.primrec_bandWord_inf`,
`CatLib.ArtinBraid.primrec_bandWord_sup`), not by the source's rewriting of the left-canonical form, so no
polynomial bound on the running time is proved; and the decision procedure does not watch for a
repeat: it cycles, and then decycles, a number of times that bounds the number of braids between
the two powers of `δ`, after which the braid reached repeats, and it conjugates for a number of
rounds that bounds the size of the super summit set. -/
theorem conjugacy_problem_decidable (n : ℕ) (hn : 2 ≤ n) :
    ∃ c d : GroupOn n → GroupOn n,
      (∀ W W' : GroupOn n,
        Garside.IsCycling (bandGenerators n) (dualGarside n) W W' ↔ W' = c W) ∧
      (∀ W W' : GroupOn n,
        Garside.IsDecycling (bandGenerators n) (dualGarside n) W W' ↔ W' = d W) ∧
      (∃ cw dw : List ((Fin n × Fin n) × Bool) → List ((Fin n × Fin n) × Bool),
        Computable cw ∧ Computable dw ∧
          ∀ w : List ((Fin n × Fin n) × Bool),
            bandMk n (FreeGroup.mk (cw w)) = c (bandMk n (FreeGroup.mk w)) ∧
              bandMk n (FreeGroup.mk (dw w)) = d (bandMk n (FreeGroup.mk w))) ∧
      (∃ infw supw : List ((Fin n × Fin n) × Bool) → ℤ,
        Computable infw ∧ Computable supw ∧
          ∀ w : List ((Fin n × Fin n) × Bool),
            infw w =
                Garside.inf (bandGenerators n) (dualGarside n) (bandMk n (FreeGroup.mk w)) ∧
              supw w =
                Garside.sup (bandGenerators n) (dualGarside n) (bandMk n (FreeGroup.mk w))) ∧
      ComputablePred (fun p : List ((Fin n × Fin n) × Bool) × List ((Fin n × Fin n) × Bool) =>
        bandMk n (FreeGroup.mk p.1) = bandMk n (FreeGroup.mk p.2)) ∧
      (Garside.simples (bandGenerators n) (dualGarside n)).Finite ∧
      (∀ W : GroupOn n,
        (∃ i j : ℕ, i < j ∧ c^[i] W = c^[j] W) ∧ ∃ k l : ℕ, k < l ∧ d^[k] W = d^[l] W) ∧
      (∀ (W V W' V' : GroupOn n) (i j k l i' j' k' l' : ℕ),
        i < j → c^[i] W = c^[j] W → k < l → d^[k] (c^[j] W) = d^[l] (c^[j] W) →
        W' = d^[l] (c^[j] W) →
        i' < j' → c^[i'] V = c^[j'] V → k' < l' → d^[k'] (c^[j'] V) = d^[l'] (c^[j'] V) →
        V' = d^[l'] (c^[j'] V) →
          W' ∈ Garside.superSummitSet (bandGenerators n) (dualGarside n) W ∧
          V' ∈ Garside.superSummitSet (bandGenerators n) (dualGarside n) V ∧
          ((Garside.inf (bandGenerators n) (dualGarside n) W' ≠
                Garside.inf (bandGenerators n) (dualGarside n) V' ∨
              Garside.sup (bandGenerators n) (dualGarside n) W' ≠
                Garside.sup (bandGenerators n) (dualGarside n) V') →
            ¬∃ X : GroupOn n, X⁻¹ * W * X = V) ∧
          (Garside.superSummitSet (bandGenerators n) (dualGarside n) V).Finite ∧
          Garside.superSummitSet (bandGenerators n) (dualGarside n) V =
            ⋂₀ {T : Set (GroupOn n) | V' ∈ T ∧
              ∀ X ∈ T, ∀ A ∈ Garside.simples (bandGenerators n) (dualGarside n),
                Garside.inf (bandGenerators n) (dualGarside n) (A⁻¹ * X * A) =
                    Garside.inf (bandGenerators n) (dualGarside n) V' →
                  Garside.sup (bandGenerators n) (dualGarside n) (A⁻¹ * X * A) =
                      Garside.sup (bandGenerators n) (dualGarside n) V' →
                    A⁻¹ * X * A ∈ T} ∧
          ((∃ X : GroupOn n, X⁻¹ * W * X = V) ↔
            W' ∈ Garside.superSummitSet (bandGenerators n) (dualGarside n) V)) ∧
      ComputablePred (fun p : List ((Fin n × Fin n) × Bool) × List ((Fin n × Fin n) × Bool) =>
        ∃ X : GroupOn n,
          X⁻¹ * bandMk n (FreeGroup.mk p.1) * X = bandMk n (FreeGroup.mk p.2)) := by
  have h := dualSummitHyp n hn
  obtain ⟨c, hc⟩ := h.exists_forall_isCycling_iff
  obtain ⟨d, hd⟩ := h.exists_forall_isDecycling_iff
  have hcs : ∀ W, IsCyclingStep (bandGenerators n) (dualGarside n) W (c W) :=
    fun W => h.isCycling_iff_isCyclingStep.1 ((hc W (c W)).2 rfl)
  have hds : ∀ W, IsDecyclingStep (bandGenerators n) (dualGarside n) W (d W) :=
    fun W => h.isDecycling_iff_isDecyclingStep.1 ((hd W (d W)).2 rfl)
  obtain ⟨cw, hcw, hcws⟩ := exists_primrec_bandWord_cycling hn
  obtain ⟨dw, hdw, hdws⟩ := exists_primrec_bandWord_decycling hn
  refine ⟨c, d, hc, hd,
    ⟨cw, dw, hcw.to_comp, hdw.to_comp, fun w =>
      ⟨h.isCyclingStep_unique (hcws w) (hcs _), h.isDecyclingStep_unique (hdws w) (hds _)⟩⟩,
    ⟨_, _, (primrec_bandWord_inf hn).to_comp, (primrec_bandWord_sup hn).to_comp,
      fun w => ⟨rfl, rfl⟩⟩,
    (primrecPred_bandWord_eq n).computablePred, h.finite_simples,
    fun W => ⟨h.exists_iterate_cycling_repeat hcs W, h.exists_iterate_decycling_repeat hds W⟩,
    ?_, ?_⟩
  · intro W V W' V' i j k l i' j' k' l' hij hrep hkl hrep' hW' hij' hrepV hkl' hrepV' hV'
    have hWm : W' ∈ Garside.superSummitSet (bandGenerators n) (dualGarside n) W := by
      rw [hW']
      exact h.iterate_mem_superSummitSet hcs hds hij hrep hkl hrep'
    have hVm : V' ∈ Garside.superSummitSet (bandGenerators n) (dualGarside n) V := by
      rw [hV']
      exact h.iterate_mem_superSummitSet hcs hds hij' hrepV hkl' hrepV'
    refine ⟨hWm, hVm, fun hne => ?_, h.superSummitSet_finite V, h.superSummitSet_eq_sInter hVm,
      ?_⟩
    · rw [exists_inv_mul_mul_eq_iff_isConj]
      exact not_isConj_of_inf_ne_or_sup_ne hWm hVm hne
    · rw [exists_inv_mul_mul_eq_iff_isConj]
      exact isConj_iff_mem_superSummitSet hWm
  · exact computablePred_bandWord_conj hn

end CatLib.ArtinBraid
