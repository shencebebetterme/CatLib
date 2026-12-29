/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-12 20:22:04 +08:00
-/
module

public import CatLib.Models.VerlindeTwo.Blocks
public import Mathlib.CategoryTheory.Monoidal.Transport

/-! # Tensor coordinates on the level-two trace quotient

The coordinates of a module are its multiplicity spaces at the
three alcove modules. A homogeneous basis is realized by a direct
sum of these modules. The tensor structure is given in these coordinates
by the truncated tensor product and the quantum change of path bases.
-/

@[expose] public section
noncomputable section
namespace CatLib.VerlindeTwo.Summand
open CategoryTheory Limits MonoidalCategory
attribute [local instance] Abelian.hasFiniteBiproducts
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 900000

variable {k : Type} [Field k] [CharZero k] {q : k} (hq : IsPrimitiveRoot q 8)
local notation "D" => generators hq
local notation "M" => SchurGenerators.multiplicities (generators hq)

/-- The multiplicity functor realizes all finite graded spaces. -/
def comparison : Quotient hq ≌ Reduced hq := (D).comparison

instance : (comparison hq).functor.Additive :=
  inferInstanceAs (M).Additive

instance : (comparison hq).functor.Linear k :=
  inferInstanceAs ((M).Linear k)

def comparisonSimple (i : TambaraYamagami.Label (ZMod 2)) :
    (comparison hq).functor.obj (simpleObject hq i) ≅
      (GradedVec.line k i : Reduced hq) :=
  (D).generatorIso i

/-- The truncated tensor product on the quantum trace quotient. -/
instance tensorStructure : MonoidalCategory (Quotient hq) :=
  Monoidal.transport (comparison hq).symm

instance : (comparison hq).inverse.Monoidal :=
  inferInstanceAs (Monoidal.equivalenceTransported (comparison hq).symm).functor.Monoidal

instance : (comparison hq).functor.Monoidal :=
  inferInstanceAs (Monoidal.equivalenceTransported (comparison hq).symm).inverse.Monoidal

end CatLib.VerlindeTwo.Summand
