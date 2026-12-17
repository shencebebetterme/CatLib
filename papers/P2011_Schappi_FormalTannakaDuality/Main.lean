/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-16 17:12:12 +08:00
-/
module

public import CatLib.TwoCategory.Gray.Braided.Adjoint
public import CatLib.TwoCategory.Gray.Braided.Compare
public import CatLib.TwoCategory.Gray.Braided.Ordered
public import CatLib.TwoCategory.Gray.Braided.Symmetry
public import CatLib.TwoCategory.Gray.Braided.Transparency

/-! # The formal theory of Tannaka duality

Daniel Schäppi (2011). [Source](https://arxiv.org/abs/1112.5213)

Relate symmetry to the adjoint triangle and construct coherent contractions from a syllepsis.

[Paper 96 · scope and proofs](../../docs/papers/HigherCenters.md#p96)
-/

open CategoryTheory CatLib CatLib.TwoCategory

#check Gray.Crossing.Cancellation.cancelR
#check Gray.Crossing.Cancellation.cancelS
#check Gray.Syllepsis.reverse
#check Gray.Syllepsis.inverseIso
#check Gray.triple_iff_triangle
#check Gray.Symmetry.component
#check Gray.Symmetry.ofTriangle
#check Gray.Ordered.symmetryOfComm
#check Gray.Syllepsis.transparent
