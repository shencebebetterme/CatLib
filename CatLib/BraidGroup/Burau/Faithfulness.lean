/-
Copyright 2026 Anthropic PBC. Apache-2.0.
Adapted for CatLib from quantum-topology 4934c65, Burau/Faithfulness/Proofs.
-/
module

public import CatLib.BraidGroup.Burau.Kernel
public import CatLib.BraidGroup.Burau.Three
public import CatLib.BraidGroup.Burau.Rows

@[expose] public section

namespace CatLib.Burau

/-- On five or more strands the reduced Burau representation in row form has a non-trivial kernel.

Route: departs from the survey, which derives the theorem from a criterion by two arcs in the
punctured disc, its Theorem 13, one case of which is due to Long and Paton; the criterion is not
used here. The explicit element is Bigelow's all the same:
`Burau.exists_ne_one_reducedBurau_eq_one` checks by computation, in the column form, that it lies
in the kernel and is not `1`, and `Burau.rowReducedBurau_eq_one_iff_reverse` carries it to the row
form by reversal of words. -/
theorem exists_ne_one_rowReducedBurau_eq_one {n : ℕ} (hn : 5 ≤ n) :
    ∃ β : CatLib.ArtinBraid.GroupOn n, β ≠ 1 ∧ rowReducedBurau n β = 1 := by
  obtain ⟨β, hne, h⟩ := exists_ne_one_reducedBurau_eq_one hn
  refine ⟨(CatLib.ArtinBraid.GroupOn.reverse n β).unop, fun h' => hne ?_, ?_⟩
  · exact CatLib.ArtinBraid.GroupOn.unop_reverse_eq_one_iff.mp h'
  · rw [rowReducedBurau_eq_one_iff_reverse, CatLib.ArtinBraid.GroupOn.unop_reverse_unop_reverse]
    exact h

end CatLib.Burau
