/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-27 14:23:31 +08:00
-/
module

public import CatLib.BraidGroup

/-! # Braid groups

The classical and dual positive monoids give normal forms on the same Artin
group. Its order can also be used to decide equality directly on words.
-/

open CatLib

-- Actions, torsion and order
#check ArtinBraid.artinRepresentation_faithful
#check ArtinBraid.GroupOn.pow_ne_one
#check ArtinBraid.GroupOn.dehornoy_word_problem
#check ArtinBraid.GroupOn.dehornoy_not_right_invariant

-- Positive monoids and normal forms
#check ArtinBraid.existsUnique_greedy_normal_form
#check ArtinBraid.existsUnique_left_canonical_form
#check ArtinBraid.squareHom_injective

-- Linear representations and traces
#check LawrenceKrammer.braidGroup_linear
#check HeckeAlgebra.existsUnique_isMarkovTrace
