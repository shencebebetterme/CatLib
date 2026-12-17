/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-11 21:54:46 +08:00
-/
import CatLib.TensorCategory.Module.DoubleDualFull
import CatLib.TensorCategory.Module.FaithfulAction

/-! The canonical double-dual functor is fully faithful without semisimplicity. -/

noncomputable section
open CatLib CategoryTheory MonoidalCategory MonoidalLeftAction
open CatLib.DualModuleCategory
open scoped MonoidalLeftAction

universe u v w z
variable (k : Type*) [Field k] {C : Type u} [Category.{v} C] [FiniteMultitensorCategory k C]
  {M : Type w} [Category.{z} M] [Abelian M] [Linear k M]
  [MonoidalLeftAction C M] [LinearModuleCategory C M k]

example (m : M) [(actionRight C m).Faithful] (X : C) :
    Epi (orbitCounit k m X) := inferInstance

example (m : M) [(actionRight C m).Faithful] :
    (doubleDualAction k C M).FullyFaithful :=
  doubleDualFullyFaithfulOfFaithfulOrbit (C := C) k m

example (hf : IsFaithfulModuleCategory C M) :
    (doubleDualAction k C M).Full ∧ (doubleDualAction k C M).Faithful := by
  obtain ⟨m, hm⟩ := hf.exists_faithful_actionRight k
  let ff := doubleDualFullyFaithfulOfFaithfulOrbit (C := C) k m
  exact ⟨ff.full, ff.faithful⟩

#print axioms orbitLeftAdjoint
#print axioms orbitCounit_epi
#print axioms doubleDualFaithfulOfFaithfulOrbit
#print axioms exists_translation_of_epi
#print axioms rankOne_comm_unit
#print axioms doubleDualFullOfEpi
#print axioms doubleDualFullyFaithfulOfFaithfulOrbit
