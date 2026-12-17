/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-11 18:52:59 +08:00
-/
module

public import CatLib.TensorCategory.Equivariantization
public import CatLib.TensorCategory.Module.InvertibleAction
public import Mathlib.GroupTheory.Index

/-!
# Orbits and stabilizers of simple objects

The stabilizer in EGNO 4.15.8 fixes the *isomorphism class* of a simple
object. Specializing the action of a family of invertible objects to the
discrete group category gives the action on simple classes directly.
-/

@[expose] public section
noncomputable section
namespace CatLib.CategoricalGroupAction

open CategoryTheory Limits

variable (G C : Type*) [Group G] [Category* C] [CategoricalGroupAction G C]
    [HasZeroMorphisms C]

/-- The action on the set of simple isomorphism classes, `g • [X] = [T g X]`. -/
@[instance_reducible] def simpleAction : MulAction G (SimpleClass C) :=
  groupFamilySimpleAction (C := Discrete G) C Discrete.mk (Iso.refl _)
    (fun _ _ => Iso.refl _)

variable {C} (X : C) [Simple X]

/-- The subgroup `G_X` that stabilizes the class of `X`. -/
def simpleStabilizer : Subgroup G :=
  letI := simpleAction G C
  MulAction.stabilizer G (SimpleClass.of X)

/-- The set of distinct simple isomorphism classes among the translates of `X`. -/
def simpleOrbit : Set (SimpleClass C) :=
  letI := simpleAction G C
  MulAction.orbit G (SimpleClass.of X)

/-- The chosen representative of a translated class represents the actual translate. -/
def simpleActionRep (g : G) :
    letI := simpleAction G C
    (g • SimpleClass.of X).rep ≅ (act C g).obj X :=
  groupFamilySimpleActionRep (C := Discrete G) C Discrete.mk (Iso.refl _)
    (fun _ _ => Iso.refl _) g (SimpleClass.of X) ≪≫ (act C g).mapIso (SimpleClass.repOfIso X)

/-- The stabilizer condition is the existence of an isomorphism `T g X ≅ X`. -/
theorem mem_simpleStabilizer_iff (g : G) :
    g ∈ simpleStabilizer G X ↔ Nonempty ((act C g).obj X ≅ X) := by
  let := simpleAction G C
  change g • SimpleClass.of X = SimpleClass.of X ↔ _
  constructor
  · intro h
    exact ⟨(simpleActionRep G X g).symm ≪≫ eqToIso (congrArg SimpleClass.rep h) ≪≫
      SimpleClass.repOfIso X⟩
  · rintro ⟨e⟩
    exact (SimpleClass.of_rep _).symm.trans (SimpleClass.of_eq_iff.mpr
      ⟨simpleActionRep G X g ≪≫ e⟩)

/-- Orbit membership can be checked on any chosen representative. -/
theorem mem_simpleOrbit_iff (i : SimpleClass C) :
    i ∈ simpleOrbit G X ↔ ∃ g : G, Nonempty (i.rep ≅ (act C g).obj X) := by
  let := simpleAction G C
  change (∃ g : G, g • SimpleClass.of X = i) ↔ _
  constructor
  · rintro ⟨g, rfl⟩
    exact ⟨g, ⟨simpleActionRep G X g⟩⟩
  · rintro ⟨g, ⟨e⟩⟩
    refine ⟨g, ?_⟩
    simpa only [SimpleClass.of_rep] using
      SimpleClass.of_eq_iff.mpr ⟨simpleActionRep G X g ≪≫ e.symm⟩

/-- Orbit-stabilizer counts distinct translates, rather than elements of the acting group. -/
theorem simpleOrbit_ncard : (simpleOrbit G X).ncard = (simpleStabilizer G X).index := by
  let := simpleAction G C
  exact (MulAction.index_stabilizer G (SimpleClass.of X)).symm

end CatLib.CategoricalGroupAction
