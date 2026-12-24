/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-24 14:12:18 +08:00
-/
module

public import CatLib.TensorCategory.Equivariantization.TensorChannel
public import Mathlib.GroupTheory.GroupAction.Quotient

/-! # The distinct translates of a constituent

A left coset of `G_Y` selects an actual object `T t Y`. Its isomorphism
class is independent of the representative. The diagonal action on pairs
of cosets restricts to the inertia group of a third object.
-/

@[expose] public section
noncomputable section
namespace CatLib.CategoricalGroupAction
open CategoryTheory EquivariantObject MulAction
set_option backward.isDefEq.respectTransparency false
variable {G C : Type*} [Group G] [Category* C] [CategoricalGroupAction G C]
  [Abelian C] {U V W Y Z : C} [Simple U] [Simple V] [Simple W] [Simple Y] [Simple Z]

/-- The translate representing a left coset of the inertia group. -/
def orbitLabel (Y : C) [Simple Y] (i : G ⧸ simpleStabilizer G Y) : C :=
  (act C i.out).obj Y

instance simple_orbitLabel (i : G ⧸ simpleStabilizer G Y) : Simple (orbitLabel Y i) :=
  simple_obj (act C i.out) Y

theorem simpleClass_act (Y : C) [Simple Y] (g : G) :
    letI := simpleAction G C
    letI := simple_obj (act C g) Y
    SimpleClass.of ((act C g).obj Y) = g • SimpleClass.of Y := by
  let := simpleAction G C
  let := simple_obj (act C g) Y
  exact (SimpleClass.of_eq_iff.mpr ⟨(simpleActionRep G Y g).symm⟩).trans
    (SimpleClass.of_rep _)

/-- Passing from a coset to the isomorphism class of its label is the
inverse of orbit-stabilizer. -/
theorem orbitLabel_class (i : G ⧸ simpleStabilizer G Y) :
    letI := simpleAction G C
    SimpleClass.of (orbitLabel Y i) =
      ((orbitEquivQuotientStabilizer G (SimpleClass.of Y)).symm i).val := by
  let := simpleAction G C
  refine (simpleClass_act Y i.out).trans ?_
  rw [← orbitEquivQuotientStabilizer_symm_apply, QuotientGroup.out_eq']

theorem orbitLabel_injective (Y : C) [Simple Y] :
    Function.Injective (fun i : G ⧸ simpleStabilizer G Y => SimpleClass.of (orbitLabel Y i)) := by
  let := simpleAction G C
  intro i j h
  dsimp only at h
  rw [orbitLabel_class, orbitLabel_class] at h
  exact (orbitEquivQuotientStabilizer G (SimpleClass.of Y)).symm.injective (Subtype.ext h)

/-- The representative of a quotient element is isomorphic to any
translate belonging to that coset. -/
def orbitLabelIso (Y : C) [Simple Y] (g : G) :
    orbitLabel Y (QuotientGroup.mk g) ≅ (act C g).obj Y := by
  letI := simpleAction G C
  letI := simple_obj (act C g) Y
  apply Classical.choice
  rw [← SimpleClass.of_eq_iff, orbitLabel_class, simpleClass_act]
  exact orbitEquivQuotientStabilizer_symm_apply G _ g

/-- Transport to the representative of the translated coset. -/
def orbitLabelMove (g : G) (i : G ⧸ simpleStabilizer G Y) :
    (act C g).obj (orbitLabel Y i) ≅ orbitLabel Y (g • i) := by
  refine (mulIso C g i.out).app Y ≪≫ (orbitLabelIso Y (g * i.out)).symm ≪≫
    eqToIso (congrArg (orbitLabel Y) ?_)
  change g • (QuotientGroup.mk i.out : G ⧸ simpleStabilizer G Y) = g • i
  rw [QuotientGroup.out_eq']

/-- Stabilizing a coset is equivalent to stabilizing its label. -/
theorem smul_orbitLabel_iff (g : G) (i : G ⧸ simpleStabilizer G Y) :
    g • i = i ↔ g ∈ simpleStabilizer G (orbitLabel Y i) := by
  rw [mem_simpleStabilizer_iff]
  constructor
  · intro h
    exact ⟨orbitLabelMove g i ≪≫ eqToIso (congrArg (orbitLabel Y) h)⟩
  · rintro ⟨e⟩
    exact orbitLabel_injective Y (SimpleClass.of_eq_iff.mpr ⟨(orbitLabelMove g i).symm ≪≫ e⟩)

/-- The subgroup fixing all three isomorphism classes. -/
def tripleStabilizer (G : Type*) [Group G] [CategoricalGroupAction G C]
    (U V W : C) [Simple U] [Simple V] [Simple W] : Subgroup G :=
  simpleStabilizer G U ⊓ (simpleStabilizer G V ⊓ simpleStabilizer G W)

/-- Pairs of translates indexed by the two sets of left cosets. -/
abbrev LabelPairs (G : Type*) [Group G] [CategoricalGroupAction G C]
    (Y Z : C) [Simple Y] [Simple Z] :=
  (G ⧸ simpleStabilizer G Y) × (G ⧸ simpleStabilizer G Z)

/-- The indexing set of the ungrouped orbit sum in (3.6). -/
abbrev FusionOrbits (G : Type*) [Group G] [CategoricalGroupAction G C]
    (U Y Z : C) [Simple U] [Simple Y] [Simple Z] :=
  orbitRel.Quotient (simpleStabilizer G U) (LabelPairs G Y Z)

theorem smul_pair_iff (g : simpleStabilizer G U) (i : LabelPairs G Y Z) :
    g • i = i ↔ g.val ∈ tripleStabilizer G U (orbitLabel Y i.1) (orbitLabel Z i.2) := by
  change (g.val • i.1, g.val • i.2) = (i.1, i.2) ↔ _ ∧ _ ∧ _
  rw [Prod.mk.injEq, smul_orbitLabel_iff, smul_orbitLabel_iff]
  exact ⟨fun h => ⟨g.property, h⟩, fun h => h.2⟩

variable (k : Type*) [Field k] [Linear k C] [LocallyFinite k C] [Finite G]
include k in
/-- The labels exhaust the constituents of the underlying object. -/
theorem orbitLabel_supports {B : EquivariantObject G C} [Simple B]
    {f : Y ⟶ B.obj} (hf : f ≠ 0) :
    Semisimple.Supports (orbitLabel (G := G) Y) B.obj where
  separated _ _ t := orbitLabel_injective Y (SimpleClass.of_eq_iff.mpr ⟨t⟩)
  covers X _ t ht := by
    obtain ⟨g, ⟨e⟩⟩ := exists_iso_act_of_nonzero k (Y := B) hf ht
    exact ⟨QuotientGroup.mk g, ⟨e ≪≫ (orbitLabelIso Y g).symm⟩⟩
  semisimple := semisimple_obj_of_simple k B

end CatLib.CategoricalGroupAction
