/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-12 20:17:00 +08:00
-/
module

public import CatLib.Models.VerlindeTwo.TraceCategory
public import CatLib.HopfAlgebra.Quantum.SL2.SourceMonoidal

/-! # Rebracketing the based tensor words

The presentation of a tensor word is left-associated. Any reindexing
intertwining the full actions exhibits the reindexed module as a summand.
In particular the two three-factor actions give isomorphic objects of the
source category, before imposing any trace relations.
-/

@[expose] public section
noncomputable section
namespace CatLib.VerlindeTwo
open Matrix CategoryTheory
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 750000

open QuantumSL2.Generators.Summand
variable {k : Type} [Field k] {q : k} (hq : IsPrimitiveRoot q 8)

namespace Summand

variable (a b c : Weight)
local notation "V" => alcove hq

def leftTriple : Summand hq := tensorObj (tensorObj (V a) (V b)) (V c)
def rightTriple : Summand hq := tensorObj (V a) (tensorObj (V b) (V c))

/-- The ordinary tensor associator on the full three-factor modules. -/
def tripleIso : leftTriple hq a b c ≅ rightTriple hq a b c :=
  tensorAssoc (V a) (V b) (V c)

/-- Pass the genuine reassociation map through the categorical quotient. -/
def projectedAssoc :
    (project hq).obj (leftTriple hq a b c) ≅ (project hq).obj (rightTriple hq a b c) :=
  (project hq).mapIso (tripleIso hq a b c)

end Summand
end CatLib.VerlindeTwo
