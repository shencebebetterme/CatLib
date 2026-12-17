/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-14 19:38:20 +08:00
-/
import CatLib.Modular.WZW.LongestTrace

open CategoryTheory CatLib CatLib.WZW

example {t : DynkinType} {k : ℕ} (h : t.LongestAction k)
    (a b : Weight t k) (ha : a.IsMinuscule) (hb : b.IsMinuscule) :
    (h.pivotal.leftTrace (doubleBraiding (h.line a) (h.line b)).hom).hom.hom.val.hom.hom (1 : ℂ) =
      t.normalizedS k a b / t.normalizedS k (Weight.vacuum t k) (Weight.vacuum t k) :=
  h.hopfLink a b (a.hasAlcoveCharacter_of_minuscule ha) (b.hasAlcoveCharacter_of_minuscule hb)

#print axioms DynkinType.LongestAction.hopfLink
