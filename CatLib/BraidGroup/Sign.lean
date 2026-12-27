/-
Copyright 2026 Anthropic PBC. Apache-2.0.
Adapted for CatLib from quantum-topology 4934c65, Braid/Dehornoy.
-/
module

public import CatLib.BraidGroup.Words

@[expose] public section

/-!
# The Dehornoy ordering of the braid groups

A word in the Artin generators and their inverses is `σ_i`-positive when the generator of least
index that occurs in it is `σ_i` and occurs only with exponent `+1`. A braid is `σ`-positive when
some such word represents it, and `σ`-negative when its inverse is `σ`-positive. The Dehornoy
ordering compares two braids `β`, `β'` by asking whether `β⁻¹ * β'` is `σ`-positive.

## Main definitions

* `CatLib.ArtinBraid.IsSigmaPositiveWord i w`: the word `w` is `σ_i`-positive.
* `CatLib.ArtinBraid.GroupOn.IsSigmaPositive β`: the braid `β` is `σ`-positive.
* `CatLib.ArtinBraid.GroupOn.IsSigmaNegative β`: the braid `β` is `σ`-negative.
* `CatLib.ArtinBraid.GroupOn.DehornoyLT β β'`: `β` is smaller than `β'` in the Dehornoy ordering.

That `DehornoyLT` is a strict total order is Dehornoy's theorem; it is not part of the definitions.
-/

namespace CatLib.ArtinBraid

variable {n : ℕ}

/-- A word `w` in the Artin generators of `B_n` and their inverses is `σ_i`-positive when the
letter `σ_i` occurs in it, the letter `σ_i⁻¹` does not, and every letter has index at least `i`.
A word is a list of letters; the letter `(j, true)` is the generator `σ j` and the letter
`(j, false)` is its inverse.

See more: fgrrw-ordering-braid-groups p.8 ; clay-rolfsen-ordered-groups p.85
Convention: generators are numbered from 0 as in `CatLib.ArtinBraid.GroupOn.σ`, so the index `i` is the σ_{i+1} of the sources. -/
def IsSigmaPositiveWord (i : Fin (n - 1)) (w : List (Fin (n - 1) × Bool)) : Prop :=
  (i, true) ∈ w ∧ (i, false) ∉ w ∧ ∀ p ∈ w, i ≤ p.1

instance (i : Fin (n - 1)) (w : List (Fin (n - 1) × Bool)) :
    Decidable (IsSigmaPositiveWord i w) := by
  unfold IsSigmaPositiveWord
  infer_instance

namespace GroupOn

/-- A braid is `σ`-positive when, for some index `i`, it is represented by a `σ_i`-positive word:
the braid is the product of the letters of the word, where the letter `(j, true)` is the
generator `σ j` and the letter `(j, false)` is its inverse. The `σ`-positive braids form the
positive cone of the Dehornoy ordering.

See more: fgrrw-ordering-braid-groups p.9 ; clay-rolfsen-ordered-groups p.85 -/
def IsSigmaPositive (β : GroupOn n) : Prop :=
  ∃ (i : Fin (n - 1)) (w : List (Fin (n - 1) × Bool)),
    IsSigmaPositiveWord i w ∧ (w.map fun p => cond p.2 (σ p.1) (σ p.1)⁻¹).prod = β

/-- A braid is `σ`-negative when its inverse is `σ`-positive.

See more: fgrrw-ordering-braid-groups p.9 -/
def IsSigmaNegative (β : GroupOn n) : Prop :=
  IsSigmaPositive β⁻¹

/-- The Dehornoy ordering of `B_n`, as a relation: `β` is smaller than `β'` when `β⁻¹ * β'` is
`σ`-positive.

See more: clay-rolfsen-ordered-groups p.85
Convention: the form invariant under left multiplication, `β⁻¹ * β'` being `σ`-positive; other sources use the right-invariant form. -/
def DehornoyLT (β β' : GroupOn n) : Prop :=
  IsSigmaPositive (β⁻¹ * β')

end GroupOn

end CatLib.ArtinBraid
