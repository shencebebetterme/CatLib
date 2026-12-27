/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-27 12:36:33 +08:00
-/
import CatLib.FusionCategory.Fermionic.MarkedSeparation

/-! # Distinct minimal extensions of super vector spaces -/

open CatLib CatLib.TensorCategory

example {E F : MinimalExtension (SVec ℂ)}
    (h : (E.cls : MinimalMext (SVec ℂ)) ≠ F.cls) :
    ¬ IsBraidedEquivalent ℂ E.carrier F.carrier ∧ ¬ Witt.StablyEquivalent E.X F.X :=
  Fermionic.Extension.not_equivalent_of_cls_ne (B := SuperWitt.sVec ℂ) h

#print axioms CatLib.Fermionic.Extension.not_equivalent_of_cls_ne
