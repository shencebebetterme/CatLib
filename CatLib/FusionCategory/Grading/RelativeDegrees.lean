/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-24 17:28:14 +08:00
-/
module

public import CatLib.FusionCategory.Grading.LiftDegreeProjectors
public import CatLib.FusionCategory.Grading.RelativeTests

/-!
# The grading on the relative center

The degree of a relative central object is the degree of its carrier,
as in (18) of Gelaki–Naidu–Nikshych. Conjugation of the grading by
the action follows by testing against *all* objects in one degree.
-/

@[expose] public section
noncomputable section
namespace CatLib.FusionGrading
open CategoryTheory MonoidalCategory Limits
open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

variable {k G C : Type*} [Field k] [IsAlgClosed k] [Group G] [Category* C]
    [FusionCategory k C] [Fintype (SimpleClass C)] (γ : FusionGrading k C G)
local notation "P" => γ.component k C 1
local notation "R" => RelativeCenter (ObjectProperty.ι P)
local notation "J" => RelativeCenter.restrict (ObjectProperty.ι P)
local notation "U" => RelativeCenter.forget (ObjectProperty.ι (γ.component k C 1))

/-- Homogeneous projections commute with the relative half-braiding. -/
def relativeProjector (g : G) (Y : R) : Y ⟶ Y where
  f := (γ.degreeProjector g).app Y.1
  comm X := by
    have l (i : SimpleClass C) : γ.component k C (γ.degree i) (X.obj ⊗ i.rep) := by
      simpa using γ.tensor_support X.property ((γ.component_simple_rep _ i).mpr rfl)
    have r (i : SimpleClass C) : γ.component k C (γ.degree i) (i.rep ⊗ X.obj) := by
      simpa using γ.tensor_support ((γ.component_simple_rep _ i).mpr rfl) X.property
    have e := (γ.degreeProjector g).naturality (Y.2.β X).hom
    change (Y.2.β X).hom ≫ (γ.degreeProjector g).app ((tensorLeft X.obj).obj Y.1) =
      (γ.degreeProjector g).app ((tensorRight X.obj).obj Y.1) ≫ _ at e
    rw [γ.degreeProjector_map (tensorLeft X.obj) l, γ.degreeProjector_map (tensorRight X.obj) r] at e
    exact e.symm

variable [CharZero k]
attribute [local instance] relativeFusion

/-- The simple class index is finite by relative semisimplicity. -/
@[instance_reducible] def relativeFintype : Fintype (SimpleClass R) :=
  SimpleClass.fintype k R

attribute [local instance] relativeFintype

omit [CharZero k] in
theorem relativeLiftsDegrees : γ.LiftsDegrees (U) :=
  fun g Y => ⟨γ.relativeProjector g Y,rfl⟩

/-- The grading (18) on the relative center. -/
def relativeGrading : FusionGrading k R G := γ.relativeLiftsDegrees.grading

theorem relativeGrading_component (g : G) (Y : R) :
    γ.relativeGrading.component k R g Y ↔ γ.component k C g Y.1 :=
  γ.relativeLiftsDegrees.component g Y

theorem relativeGrading_faithful (hf : γ.IsFaithful) : γ.relativeGrading.IsFaithful :=
  γ.relativeLiftsDegrees.faithful (RelativeCenter.dominant_forget k (P).ι) hf

namespace RelativeTranslation

variable {γ} {hf : γ.IsFaithful} [CategoricalGroupAction G (RelativeCenter (γ.component k C 1).ι)]
    (s : RelativeTranslation γ hf)
open CategoricalGroupAction

include s in
/-- The test isomorphisms force conjugation of the homogeneous degrees. -/
theorem translate (g : G) {Y : R} {h : G} (hy : γ.component k C h Y.1) :
    γ.component k C (g*h*g⁻¹) ((act R g).obj Y).1 := by
  rintro i ⟨f,hf'⟩
  by_contra ne
  apply hf'
  apply γ.cancel_component hf g
  intro X hx
  rw [MonoidalPreadditive.zero_whiskerRight]
  apply (cancel_mono (s.test hx Y).hom).mp
  rw [zero_comp]
  apply γ.hom_eq_zero_of_ne (γ.tensor_support ((γ.component_simple_rep _ i).mpr rfl) hx)
    (γ.tensor_support hx hy)
  intro e
  exact ne ((eq_mul_inv_iff_mul_eq).mpr e)

include s in
theorem translate_relative (g : G) {Y : R} {h : G}
    (hy : γ.relativeGrading.component k R h Y) :
    γ.relativeGrading.component k R (g*h*g⁻¹) ((act R g).obj Y) :=
  (γ.relativeGrading_component _ _).mpr (s.translate g ((γ.relativeGrading_component _ _).mp hy))

end RelativeTranslation
end CatLib.FusionGrading
