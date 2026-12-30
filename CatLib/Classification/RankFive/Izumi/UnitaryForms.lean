/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 08:48:20 +08:00
-/
module

public import CatLib.Classification.RankFive.Izumi.Unitary
public import CatLib.Models.IzumiXu.UnitaryEquivariantization

/-! # Positive phases of the reflection equivariantization -/

@[expose] public section
open CategoryTheory CatLib CatLib.CyclicTwo CatLib.FusionTable CatLib.GradedHilbert
namespace CatLib.RankFive.Izumi
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 750000
open CatLib.IzumiXu

theorem chosen_unitary_iff (P : Realization ℂ (table_laws .izumiEquivariantization))
    (p : IsPseudoUnitary P.C) (b : Bool × Bool) :
    Nonempty (UnitaryModel (P.conjugate (Galois.automorphism .six b)).C) ↔ b.2 = false := by
  refine (unitary_conjugate_iff P p (Galois.automorphism .six b).toRatAlgEquiv).trans ?_
  rw [← Galois.chosen_unitary_iff .six b,Galois.unitary_iff]
  norm_num [Galois.d,t,Branch.mult,map_add,map_sub,map_mul,map_ofNat]

end CatLib.RankFive.Izumi
