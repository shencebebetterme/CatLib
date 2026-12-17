/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-14 21:48:00 +08:00
-/
import CatLib.Modular.WZW.TypeE6Closure

open CatLib CatLib.WZW TypeE6 DynkinType CategoryTheory MonoidalCategory
set_option backward.isDefEq.respectTransparency false
noncomputable section
variable {k : ℕ}

example (a : Weight .E₆ k) : a.HasAlcoveCharacter := characters a

example (hk : 1 ≤ k) (s : Bool) (a c : Weight .E₆ k) (i : Fin 27)
    (hi : c.degree = a.degree + step (s,i)) :
    Nonempty (Retract c.integrableModule
      (a.integrableModule ⊗ (vector hk s).integrableModule)) :=
  vector_retracts hk a c (s,i) hi

example (k : ℕ) : ModularTensorCategory ℂ (TypeE6.closed k).Supported :=
  TypeE6.modular k

#print axioms CatLib.WZW.MinusculePath.occurs_first
#print axioms CatLib.WZW.TypeE6.all_rows
#print axioms CatLib.WZW.TypeE6.characters
#print axioms CatLib.WZW.TypeE6.modular
