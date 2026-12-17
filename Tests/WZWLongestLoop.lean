/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-14 19:43:40 +08:00
-/
import CatLib.Modular.WZW.LongestLoop
import CatLib.Modular.WZW.TripleEdgeAction

open CatLib.WZW CategoryTheory

example {t : DynkinType} {k : ℕ} (a b : Weight t k) :
    ((t.longestAction k).loop b.integrableModule).app a.integrableModule =
      b.actualCharacter a • 𝟙 a.integrableModule :=
  (t.longestAction k).loop_integrable a b

example {k : ℕ} (a b : Weight .G₂ k) :
    (DynkinType.G₂.longestAction k).dimension a * b.actualCharacter a =
      (DynkinType.G₂.longestAction k).dimension b * a.actualCharacter b :=
  (DynkinType.G₂.longestAction k).hopfLink_symm a b

#print axioms DynkinType.LongestAction.loop_scalar
#print axioms DynkinType.LongestAction.hopfLink_actual
#print axioms DynkinType.LongestAction.hopfLink_symm
