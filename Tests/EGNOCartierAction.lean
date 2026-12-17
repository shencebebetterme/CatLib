/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-11 20:18:25 +08:00
-/
import CatLib.HopfAlgebra.Cartier.Action
import Mathlib.Algebra.SkewMonoidAlgebra.Lift

/-! Regression tests for conjugation in EGNO 5.10.2. -/

open Bialgebra UniversalEnvelopingAlgebra
open scoped CatLib.Cartier
universe u v
variable {k : Type u} {H : Type v} [CommRing k] [Ring H] [HopfAlgebra k H]
local notation "G" => GroupLike k H
local notation "P" => primitiveLieSubalgebra k H
local notation "U" => UniversalEnvelopingAlgebra k P

example : MulSemiringAction G U := inferInstance
example : SMulCommClass G k U := inferInstance
noncomputable example : Algebra k (SkewMonoidAlgebra U G) := inferInstance

example (g : G) (x : P) : g • ι k x = ι k (CatLib.Cartier.primitiveAction g x) :=
  CatLib.Cartier.smul_ι g x

noncomputable example : SkewMonoidAlgebra U G →ₐ[k] H :=
  SkewMonoidAlgebra.liftNCAlgHom (primitiveEnvelopingMap k H).toAlgHom
    (GroupLike.valMonoidHom k H) (fun {x g} => CatLib.Cartier.action_mul g x)

#print axioms CatLib.Cartier.conjugation
#print axioms CatLib.Cartier.isPrimitiveElem_conjugation
#print axioms CatLib.Cartier.primitiveAction
#print axioms CatLib.Cartier.primitiveAction_mul
#print axioms CatLib.Cartier.envelopingAction
#print axioms CatLib.Cartier.envelopingAction_one
#print axioms CatLib.Cartier.envelopingAction_mul
#print axioms CatLib.Cartier.smul_ι
#print axioms CatLib.Cartier.map_action
#print axioms CatLib.Cartier.action_mul
