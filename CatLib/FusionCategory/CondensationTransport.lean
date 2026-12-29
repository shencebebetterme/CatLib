/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 01:12:33 +08:00
-/
module

public import CatLib.FusionCategory.CondensableTransport
public import CatLib.TensorCategory.LocalModule.Map
public import CatLib.TensorCategory.LocalModule.Restriction

/-! # Transport of local modules along an equivalence

An equivalence sending a connected étale algebra to a given algebra class
induces a linear braided equivalence of their local module categories.
The functor first applies the ambient functor to the action and then
restricts scalars along the chosen algebra isomorphism.
-/

@[expose] public section
noncomputable section
namespace CatLib.LinearBraidedEquivalence
open CategoryTheory MonoidalCategory CondensableAlgebraClass
open scoped CategoryTheory.Obj
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 600000

variable {k : Type*} [Field k] {C D : Type*} [Category* C] [Category* D]
    [FusionCategory k C] [FusionCategory k D] [BraidedCategory C] [BraidedCategory D]
    (E : LinearBraidedEquivalence k C D) {A : C} [MonObj A] {B : D} [MonObj B]

/-- Base change and restriction of scalars respect the local tensor product
and its braiding. -/
def condensationEquivalence [IsCommMonObj A] [IsCommMonObj B]
    (sep : IsSeparableAlgebraObject A)
    (i : E.equiv.functor.mapMon.obj (Mon.mk A) ≅ Mon.mk B) :
    LinearBraidedEquivalence k (LocalModules A) (LocalModules B) := by
  let f : B ⟶ E.equiv.functor.obj A := i.inv.hom
  letI : IsMonHom f := i.inv.isMonHom_hom
  letI : IsIso f := (Mon.forget D).map_isIso i.inv
  letI := LocalModules.mapBraided E.equiv.functor sep
  letI := LocalModules.restrictScalarsBraided f
  let G := LocalModules.map E.equiv.functor A ⋙ LocalModules.restrictScalars f
  exact {
    equiv := G.asEquivalence
    braided := inferInstanceAs G.Braided
    additive := inferInstanceAs G.Additive
    linear := inferInstanceAs (G.Linear k) }

/-- In particular the local category, up to braided equivalence, depends
only on the image of the connected étale algebra class. -/
theorem localModules_of_class_eq (ha : IsConnectedEtaleAlgebraObject k A)
    (hb : IsConnectedEtaleAlgebraObject k B) (h : E.condensableClasses (of ha) = of hb) :
    letI := ha.1.1
    letI := hb.1.1
    Nonempty (LinearBraidedEquivalence k (LocalModules A) (LocalModules B)) := by
  let := ha.1.1
  let := hb.1.1
  obtain ⟨i⟩ := (of_eq_of_iff (ha.map E.equiv.functor E.equiv.fullyFaithfulFunctor) hb).mp h
  exact ⟨E.condensationEquivalence ha.1.2 i⟩

end CatLib.LinearBraidedEquivalence
