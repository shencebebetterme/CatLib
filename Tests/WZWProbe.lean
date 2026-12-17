/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-14 20:00:04 +08:00
-/
import CatLib.Modular.WZW.ProbeSeparation
import CatLib.Modular.WZW.BoundedAbove

open CategoryTheory MonoidalCategory CatLib.WZW CatLib.WZW.DynkinType
open CatLib.QuantumGroup.Lusztig

variable {t : DynkinType} {k : ℕ}

example (hk : 1 ≤ k) (a b : Weight t (k+1))
    (h : ∀ Y : t.TypeOneModules k, t.probeValue k Y a.val = t.probeValue k Y b.val) :
    a = b := by
  by_contra ne
  obtain ⟨Y,hn⟩ := t.exists_probe_ne k hk ne
  exact hn (h Y)

example (a : Weight t k) {X Y : t.TypeOneModules k}
    (f : X ⟶ a.integrableModule ⊗ (a.integrableModule)ᘁ) [Mono f] (g : X ⟶ Y) [Epi g]
    [Simple Y] : ∃ (b : Weight t (k+k)) (x : Y.obj.obj.V), GradedHighest b.val Y.obj x ∧
      ∀ i, t.height (Y.obj.p.degree i) ≤ t.height b.degree := by
  have h := BoundedAbove.of_levelBound a.levelBound
  exact (((h.tensor h.dual).of_mono f).of_epi g).highest

#print axioms affineRelated_of_probe
#print axioms exists_probe_ne
#print axioms BoundedAbove.dual
#print axioms BoundedAbove.highest
