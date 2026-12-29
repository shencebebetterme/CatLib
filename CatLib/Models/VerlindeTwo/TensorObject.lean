/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-12 20:26:58 +08:00
-/
module

public import CatLib.Models.VerlindeTwo.Reassociate
public import CatLib.HopfAlgebra.Quantum.SL2.SourceMonoidal
public import CatLib.Models.VerlindeTwo.QuotientChannels

/-! # Coordinates for two- and three-letter tensor words -/

@[expose] public section
noncomputable section
namespace CatLib.VerlindeTwo.Summand
open QuantumSL2.Generators.Summand CategoryTheory
variable {k : Type} [Field k] {q : k}

/-- On two alcove modules the coordinate comparison is the identity matrix. -/
def tensorPairIso (hq : IsPrimitiveRoot q 8) (a b : Weight) :
    tensorObj (alcove hq a) (alcove hq b) ≅ pair hq a b :=
  presentationIso _ _ _

def tensorLeftIso (hq : IsPrimitiveRoot q 8) (a b c : Weight) :
    tensorObj (pair hq a b) (alcove hq c) ≅ leftTriple hq a b c :=
  presentationIso _ _ _

def tensorRightIso (hq : IsPrimitiveRoot q 8) (a b c : Weight) :
    tensorObj (alcove hq a) (pair hq b c) ≅ rightTriple hq a b c :=
  presentationIso _ _ _

end CatLib.VerlindeTwo.Summand
