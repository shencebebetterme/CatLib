/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-24 14:08:56 +08:00
-/
module

public import CatLib.TensorCategory.Equivariantization.StabilizerProjective

/-! # Normalized isomorphisms on inertia groups

Write the cocycle of the stabilizer extension on the actual comparison
arrows, with the conventions of Burciu–Natale (2.7).
-/

@[expose] public section
noncomputable section
namespace CatLib.CategoricalGroupAction
open CategoryTheory StabilizerLift ProjectiveRep
set_option backward.isDefEq.respectTransparency false

/-- A choice of the isomorphisms `c g : T g X ≅ X` normalized at `1`.
No compatibility with products is imposed. -/
structure InertiaIsos (G : Type*) [Group G] {C : Type*} [Category* C]
    [CategoricalGroupAction G C] [Abelian C] (X : C) [Simple X] where
  c (g : simpleStabilizer G X) : (act C g.val).obj X ≅ X
  unit : c 1 = (oneIso G C).app X

namespace InertiaIsos
variable {G C : Type*} [Group G] [Category* C] [CategoricalGroupAction G C]
  [Abelian C] {X : C} [Simple X]

/-- Choose representatives for all elements of the inertia group, taking
the unit comparison for the identity. -/
def choose (G : Type*) [Group G] [CategoricalGroupAction G C] (X : C) [Simple X] :
    InertiaIsos G X := by
  classical
  exact {
    c := fun g => if h : g = 1 then h ▸ (show (act C (1 : simpleStabilizer G X).val).obj X ≅ X
      from (oneIso G C).app X)
      else Classical.choice ((mem_simpleStabilizer_iff G X _).mp g.property)
    unit := by simp }

variable (k : Type*) [Field k] [IsAlgClosed k] [Linear k C] [LocallyFinite k C]
  (s : InertiaIsos G X)

/-- The normalized section `g ↦ (g, c g)`. -/
def lifts : (groupExtension k G X).Section where
  toFun g := ⟨g.val, s.c g⟩
  rightInverse_rightHom _ := rfl

@[simp] theorem lifts_one : s.lifts k 1 = 1 := by
  change StabilizerLift.mk (1 : simpleStabilizer G X).val (s.c 1) = _
  rw [s.unit]
  rfl

/-- The multiplier on `G_X`, with the inverse lift of a scalar acting
on vectors by that scalar. -/
def factor := sectionFactor (s.lifts k)

private theorem lift_product (g h : simpleStabilizer G X) :
    s.lifts k g * s.lifts k h = scale (s.factor k g h) (s.lifts k (g*h)) :=
  (section_product (s.lifts k) g h).trans (scalar_mul k G X _ _)

/-- Equation (2.7) on the inverse comparisons. -/
theorem mul_inv (g h : simpleStabilizer G X) :
    (s.c g).inv ≫ (act C g.val).map (s.c h).inv ≫ (mulIso C g.val h.val).hom.app X =
      (s.factor k g h : k) • (s.c (g * h)).inv := by
  have he : (s.lifts k g * s.lifts k h).iso =
      (scale (s.factor k g h) (s.lifts k (g*h))).iso :=
    eq_of_heq (StabilizerLift.mk.inj (s.lift_product k g h)).2
  exact (mul_iso_inv (s.lifts k g) (s.lifts k h)).symm.trans (congrArg Iso.inv he)

/-- On the forward comparisons the multiplier is inverted. -/
theorem mul_hom (g h : simpleStabilizer G X) :
    (act C g.val).map (s.c h).hom ≫ (s.c g).hom =
      (↑((s.factor k g h)⁻¹) : k) •
        ((mulIso C g.val h.val).hom.app X ≫ (s.c (g * h)).hom) := by
  have he : (s.lifts k g * s.lifts k h).iso =
      (scale (s.factor k g h) (s.lifts k (g*h))).iso :=
    eq_of_heq (StabilizerLift.mk.inj (s.lift_product k g h)).2
  have eq : (mulIso C g.val h.val).inv.app X ≫
      (act C g.val).map (s.c h).hom ≫ (s.c g).hom =
      (↑((s.factor k g h)⁻¹) : k) • (s.c (g * h)).hom := congrArg Iso.hom he
  apply (cancel_epi ((mulIso C g.val h.val).inv.app X)).mp
  rw [eq, Linear.comp_smul, Iso.inv_hom_id_app_assoc]

end InertiaIsos
end CatLib.CategoricalGroupAction
