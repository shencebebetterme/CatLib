/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-27 13:34:48 +08:00
-/
module

import CatLib.OperatorAlgebra.Subfactor.IndexProduct
import CatLib.OperatorAlgebra.Subfactor.IndexSpectrum

open CatLib.Subfactor

variable {N M P : Type} [CStarAlgebra N] [CStarAlgebra M] [CStarAlgebra P]
    {F : Standard N} {G : Standard M} {H : Standard P}
    {S : Embedding F G} {T : Embedding G H}

example (A : S.Amplification) (B : T.Amplification) :
    ∃ D : FiniteIndex (T.comp S), D.index = B.jonesIndex * A.jonesIndex :=
  ⟨B.finite.comp A.finite, by rw [FiniteIndex.index_comp, A.index_eq, B.index_eq]⟩

example (A : S.Amplification) : A.jonesIndex = 1 ↔ Function.Surjective S.ι :=
  A.jonesIndex_eq_one_iff

example (A : S.Amplification) (h : S.HasFiniteDepth) (small : A.jonesIndex < 4) :
    ∃ n : ℕ, 3 ≤ n ∧ A.jonesIndex = 4 * Real.cos (Real.pi / n) ^ 2 :=
  A.jonesIndex_of_lt_four h small
