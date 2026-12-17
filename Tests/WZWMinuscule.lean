/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-14 17:56:08 +08:00
-/
import CatLib.Modular.WZW.MinusculeCriterion
import CatLib.Modular.WZW.MinusculeCharacter

/-! # Minuscule modules at WZW parameters -/

open CatLib CatLib.WZW CategoryTheory

namespace WZWMinusculeTests

private def spin : Weight (.B 3) 1 := ⟨![0,0,1], by decide⟩
private def vectorC : Weight (.C 3) 1 := ⟨![1,0,0], by decide⟩
private def adjointA : Weight (.A 2) 2 := ⟨![1,1], by decide⟩
private def exceptional : Weight .E₆ 4 := ⟨![1,0,0,0,0,0], by decide⟩

-- The non-simply laced minuscule test is stronger than the level-one bound.
example : spin.IsMinuscule := by decide
example : vectorC.IsMinuscule := by decide
private def vectorB : Weight (.B 3) 1 := ⟨![1,0,0], by decide⟩
private def secondC : Weight (.C 3) 1 := ⟨![0,1,0], by decide⟩
private def smallF : Weight .F₄ 1 := ⟨![0,0,0,1], by decide⟩
private def smallG : Weight .G₂ 1 := ⟨![0,1], by decide⟩

example : ¬vectorB.IsMinuscule := by decide
example : ¬secondC.IsMinuscule := by decide
example : ¬smallF.IsMinuscule := by decide
example : ¬smallG.IsMinuscule := by decide
example : ¬adjointA.IsMinuscule := by decide

example {n : ℕ} (hn : 1 ≤ n) (a : Weight (.A n hn) 1) :
    Simple (a.minusculeModule (a.minuscule_level_one rfl)) := Weight.simple_minusculeModule _ _

example : spin.highestVector ≠ 0 :=
  spin.highestVector_ne_zero_of_minuscule (by decide)

example : Function.Surjective (ModuleRep.linear (exceptional.minusculeProjection
    (by decide))).hom :=
  exceptional.minusculeProjection_surjective (by decide)

example : ((DynkinType.E₆.pivotal 4).dim (exceptional.minusculeRep
    (by decide))).asHom.hom.hom (1 : ℂ) = (exceptional.qdim : ℂ) :=
  exceptional.minuscule_pivotalDim (by decide)

example : Simple (vectorC.minusculeModule (by decide)) := Weight.simple_minusculeModule _ _

#print axioms QuantumGroup.MinusculeOrbit.relations
#print axioms Weight.minuscule_iff
#print axioms Weight.simple_minusculeModule
#print axioms Weight.minusculeProjection_surjective
#print axioms Weight.highestVector_ne_zero_of_minuscule
#print axioms Weight.minuscule_hasWeylCharacter
#print axioms Weight.minuscule_pivotalDim
#print axioms Weight.minuscule_iso_iff

end WZWMinusculeTests
