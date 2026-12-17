/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-14 20:12:37 +08:00
-/
import CatLib.Modular.WZW.VerlindeProduct

open CatLib.WZW

variable {t : DynkinType} {k : ℕ}

example (a b : Weight t k) (hb : b.IsMinuscule) :
    ∑ d : Weight t k, (t.verlinde k b a d * (d.qdim : ℂ)) *
      t.probeValue k b.integrableModule d.val =
      (a.qdim : ℂ) * t.probeValue k b.integrableModule a.val *
        t.probeValue k b.integrableModule b.val :=
  t.minuscule_probe_product k a b b hb hb

#print axioms DynkinType.verlinde_probe_product
#print axioms DynkinType.minuscule_probe_product
