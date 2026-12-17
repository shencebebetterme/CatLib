/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-11 11:05:34 +08:00
-/
import CatLib.FusionCategory.Finiteness.GrothendieckMaps
import CatLib.FusionCategory.Finiteness.Pivotal

/-! # Counting Grothendieck maps and pivots over arbitrary algebraically closed fields -/

open CategoryTheory CatLib
variable (k : Type*) [Field k] [IsAlgClosed k] {C D : Type*} [Category* C] [Category* D]
    [FusionCategory k C] [FusionCategory k D]

include k in
example : {f : GrothendieckRing C →+* GrothendieckRing D |
    ∀ X : C, ∃ Y : D, f (GrothendieckRing.of X) = GrothendieckRing.of Y}.Finite :=
  GrothendieckRing.finite_preservesEffective k

example (F G : C ⥤ D) [F.Additive] [G.Additive] [F.Linear k] [G.Linear k] [F.Monoidal]
    [G.Monoidal] (e : GrothendieckRing.fusionMap k F = GrothendieckRing.fusionMap k G) :
    Nonempty (F ≅ G) := (GrothendieckRing.fusionMap_eq_iff k F G).mp e

include k in
example : Finite (PivotalStructure C) ∧ Nat.card (PivotalStructure C) ≤ Nat.card (SimpleClass C) :=
  ⟨finite_pivotalStructures k C,card_pivotalStructures_le k C⟩

example (p : PivotalStructure C) :
    Nat.card (PivotalStructure C) = Nat.card (TensorIdentityAut C) :=
  Nat.card_congr p.parameterize.symm

#print axioms GrothendieckRing.mapTensor_of
#print axioms GrothendieckRing.PreservesEffective.fpDim
#print axioms GrothendieckRing.finite_preservesEffective
#print axioms GrothendieckRing.finite_fusionMaps
#print axioms GrothendieckRing.fusionMap_eq_iff
#print axioms PivotalStructure.parameterize
#print axioms finite_pivotalStructures
#print axioms card_tensorIdentityAut_le
#print axioms card_pivotalStructures_le
