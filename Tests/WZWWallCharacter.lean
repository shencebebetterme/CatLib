/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-14 19:55:32 +08:00
-/
import CatLib.Modular.WZW.WallProjection
import CatLib.Modular.WZW.ProbeValue
import CatLib.Modular.WZW.ProbeTop

open CategoryTheory CategoryTheory.Limits CatLib.WZW CatLib.WZW.DynkinType

variable {t : DynkinType} {k : ℕ}

example (h : t.LongestAction k) (X : h.RibbonAmbient) [Simple X]
    [Fintype X.obj.obj.obj.Index] (a : Fin t.rank → ℕ) (ha : t.level a = k + 1)
    (hw : t.HasFormalCharacter k X.obj.obj.obj.p a) :
    IsZero (h.ambientProjection.obj X) :=
  h.projected_first_wall X a ha hw

example (a b : Weight t k) :
    t.probeValue k a.integrableModule b.val = a.actualCharacter b :=
  t.probeValue_integrable k a b

example (hk : 1 ≤ k) (a : Fin t.rank → ℤ) (ha : ∀ i, 0 ≤ a i) :
    ∃ X : t.TypeOneModules k, ProbeTop X a := t.exists_probe k hk a ha

#print axioms pivotalDim_first_wall
#print axioms LongestAction.projected_first_wall
#print axioms realizable_labels
#print axioms exists_probe
