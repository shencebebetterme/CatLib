/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-12 19:03:28 +08:00
-/
import CatLib.TwoCategory.Local.TwoVect.Classes

/-! Change of representatives, autoequivalence orbits and simple objects. -/

noncomputable section
open CategoryTheory MonoidalCategory CatLib CatLib.TwoCategory TwoVect BraidedModCat

namespace TwoVectLocalClassesTests
universe v u w t

section Transport

variable {k : Type w} [Field k] {C : Type t} [Category.{v} C]
  [Abelian C] [Linear k C] [MonoidalCategory C] [BraidedCategory C]
  {M N : ModCat.{v,u} k C}

example (e : Bicategory.Equivalence M N) (s : ModuleBraiding C N.carrier) :
    reindex (reverse e) (reindex e s) = s := (reindexEquiv e).left_inv s

example (e : Bicategory.Equivalence M N) (s : ModuleBraiding C N.carrier) :
    (reindexEquivalence e s).hom.obj = e.hom := rfl

/-- An autoequivalence may move braidings but acts trivially on orbits. -/
theorem orbit_fixed (e : Bicategory.Equivalence M M) (q : BraidingOrbits M) :
    orbitEquiv e q = q := by
  rw [orbitEquiv_eq e (Bicategory.Equivalence.id M)]
  refine Quotient.inductionOn q fun s => ?_
  rw [orbitEquiv_mk, reindex_id]

example (e : Bicategory.Equivalence M N) (h : FiniteBraidingOrbits M) :
    FiniteBraidingOrbits N := (finiteBraidingOrbits_iff e).mp h

end Transport

variable {k : Type w} [Field k] [IsAlgClosed k] [CharZero k]
    {C : Type u} [Category.{v} C] [MultifusionCategory k C] [BraidedCategory C]

/-- The orbit of the regular module's double braiding is always inhabited. -/
example : Nonempty (BraidingOrbits (ModCat.regular k C)) :=
  ⟨Quotient.mk _ (BraidedModCat.regular k C).braiding⟩

example (hs : FiniteSimpleObjects (ModCat.{v,u} k C))
    (hf : ∀ M : ModCat.{v,u} k C, SimpleObject M → Finite (ModuleBraiding C M.carrier)) :
    FiniteSimpleObjects (BraidedModCat.{v,u} k C) :=
  BraidedModCat.finiteSimpleObjects hs hf

/-- In the single-class case only the regular module's orbit set needs checking. -/
theorem one_class [Simple (𝟙_ C)]
    (cover : ∀ M : ModCat.{v,u} k C, SimpleObject M → Nonempty (ModuleBraiding C M.carrier) →
      Nonempty (Bicategory.Equivalence (ModCat.regular k C) M)) :
    FiniteSimpleObjects (BraidedModCat.{v,u} k C) ↔
      FiniteBraidingOrbits (ModCat.regular k C) := by
  have simple : SimpleObject (ModCat.regular k C) := (ModCat.simple_regular_iff k C).mpr inferInstance
  constructor
  · exact fun h => finiteBraidingOrbits_of_finiteSimpleObjects h _ simple
  · intro h
    exact finiteSimpleObjects_of_representatives (n := 1) (fun _ => ModCat.regular k C)
      (fun _ => simple) (fun M hM s => ⟨0, cover M hM s⟩) (fun _ => h)

end TwoVectLocalClassesTests

#print axioms BraidedModCat.reindex_eq_iff
#print axioms BraidedModCat.reindex_id
#print axioms BraidedModCat.reindex_of_iso
#print axioms BraidedModCat.reindex_chain
#print axioms BraidedModCat.reindexEquiv
#print axioms BraidedModCat.reindexEquivalence
#print axioms BraidedModCat.orbit_eq_iff
#print axioms BraidedModCat.orbitEquiv
#print axioms BraidedModCat.orbitEquiv_eq
#print axioms BraidedModCat.finiteBraidingOrbits_iff
#print axioms BraidedModCat.finiteSimpleObjects_of_representatives
#print axioms BraidedModCat.finiteSimpleObjects_of_orbits
#print axioms BraidedModCat.finiteSimpleObjects
#print axioms BraidedModCat.finiteSimpleObjects_iff_representatives
#print axioms BraidedModCat.finiteSimpleObjects_iff
#print axioms TwoVectLocalClassesTests.orbit_fixed
#print axioms TwoVectLocalClassesTests.one_class
