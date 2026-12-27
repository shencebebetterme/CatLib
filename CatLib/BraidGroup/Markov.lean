/-
Copyright 2026 Anthropic PBC. Apache-2.0.
Adapted for CatLib from quantum-topology 4934c65, Braid/Stabilisation.
-/
module

public import CatLib.BraidGroup.Pure.Basic
public import CatLib.BraidGroup.Words

@[expose] public section

/-!
# Stabilisation of braids and Markov moves

A braid on `n` strands becomes a braid on `n + 1` strands when one straight strand is added after
the last strand. Markov moves relate braids whose numbers of strands may differ: a conjugation
inside one braid group, a stabilisation, which adds a strand together with one crossing of the
two last strands, and a destabilisation, which undoes a stabilisation.

## Main definitions

* `CatLib.ArtinBraid.MarkovMove x y`: one Markov move turns the braid `x` into the braid `y`.
* `CatLib.ArtinBraid.MarkovEquiv x y`: the braids `x` and `y` are Markov equivalent.

They rest on two auxiliary definitions: `CatLib.ArtinBraid.GroupOn.inclSucc n`, the homomorphism from
`B_n` to `B_{n+1}` that adds a last strand, and `CatLib.ArtinBraid.IsStabilisation x y`, which says that the
braid `y` is a stabilisation of the braid `x`.

A braid with an unspecified number of strands is an element of the sigma type
`Σ n, GroupOn n`: a number `n` of strands together with a braid in `B_n`.
-/

namespace CatLib.ArtinBraid

/-- `IsStabilisation x y` says that the braid `y` is a stabilisation of the braid `x`. If `x` is
a braid `γ` on `n` strands, this means that `n ≥ 1` and that `y` is one of the two braids
`γ * σ i` and `γ * (σ i)⁻¹` on `n + 1` strands, where `γ` is carried into `B_{n+1}` by
`GroupOn.inclSucc` and `σ i` is the last Artin generator of `B_{n+1}`, the one whose index
satisfies `i + 1 = n`. A braid on no strand has no stabilisation. -/
def IsStabilisation (x y : Σ n, GroupOn n) : Prop :=
  ∃ i : Fin x.1, i.val + 1 = x.1 ∧
    (y = ⟨x.1 + 1, GroupOn.inclSucc x.1 x.2 * GroupOn.σ (n := x.1 + 1) i⟩ ∨
      y = ⟨x.1 + 1, GroupOn.inclSucc x.1 x.2 * (GroupOn.σ (n := x.1 + 1) i)⁻¹⟩)

/-- `MarkovMove x y` says that one Markov move turns the braid `x` into the braid `y`, where the
two braids may have different numbers of strands. There are three kinds of moves. A conjugation
replaces a braid `γ` of `B_n` by `α⁻¹ * γ * α` for some `α` in `B_n`. A stabilisation replaces a
braid `γ` of `B_n`, with `n ≥ 1`, by one of the braids `γ * σ_n` and `γ * σ_n⁻¹` of `B_{n+1}`,
where `γ` is read in `B_{n+1}` through `GroupOn.inclSucc`. A destabilisation is a
stabilisation read backwards.

See more: murakami-intro-volume-conjecture p.3; cdm-vassiliev-book p.31; clay-rolfsen-ordered-groups p.98
Convention: generators are numbered from 0, so the sources' σ_n in B_{n+1} is the generator σ i with i + 1 = n; γ is read in B_{n+1} with the added strand last, each generator keeping its index; a braid on no strand has no stabilisation. -/
def MarkovMove (x y : Σ n, GroupOn n) : Prop :=
  (∃ α : GroupOn x.1, y = ⟨x.1, α⁻¹ * x.2 * α⟩) ∨ IsStabilisation x y ∨ IsStabilisation y x

/-- `MarkovEquiv x y` says that the braids `x` and `y`, whose numbers of strands may differ, are
Markov equivalent: they are related by the equivalence relation that the Markov moves generate.

See more: birman-brendle-braids-survey p.19; murakami-intro-volume-conjecture p.3; cdm-vassiliev-book p.30 -/
def MarkovEquiv (x y : Σ n, GroupOn n) : Prop :=
  Relation.EqvGen MarkovMove x y

end CatLib.ArtinBraid
