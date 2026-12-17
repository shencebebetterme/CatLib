/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-12 17:09:25 +08:00
-/
module

public import CatLib.FusionCategory.GoodReduction.PointedLift

/-! # Tensor equivalences of lifted graded free modules

Integral two-cochains act by scalars on pairs of homogeneous components.
This realizes uniqueness of a lift on a fixed grading group by an
R-linear strong monoidal equivalence before taking any field fiber.
-/

@[expose] public section
noncomputable section
namespace CatLib.PointedForm
open CategoryTheory MonoidalCategory GradedVec
universe u

variable {R G : Type u} [CommRing R] [Group G] (A B : PointedForm R G)
set_option backward.isDefEq.respectTransparency false
attribute [local instance] diagramConvolution diagramConvolutionPreadditive diagramConvolutionLinear

/-- The category over the base ring with the chosen associator. -/
def Modules (_A : PointedForm R G) := (finiteFree R G).FullSubcategory

instance : Category A.Modules := inferInstanceAs (Category (finiteFree R G).FullSubcategory)
instance : Preadditive A.Modules := inferInstanceAs (Preadditive (finiteFree R G).FullSubcategory)
instance : Linear R A.Modules := inferInstanceAs (Linear R (finiteFree R G).FullSubcategory)
instance [Finite G] : MonoidalCategory A.Modules := A.monoidal

def changeForm : A.Modules ≌ B.Modules := CategoryTheory.Equivalence.refl

instance : (A.changeForm B).functor.Linear R := inferInstanceAs ((𝟭 A.Modules).Linear R)

/-- Scalar unit comparison lifting the unnormalized gauge. -/
def gaugeUnit [Finite G] (J : G → G → Rˣ) :
    𝟙_ B.Modules ≅ (A.changeForm B).functor.obj (𝟙_ A.Modules) := by
  apply ObjectProperty.isoMk (finiteFree R G)
  exact gradeScaleIso (fun _ => (J 1 1)⁻¹) (diagramConvolution R G).tensorUnit

/-- The change of associator acts as the identity on the underlying
graded free modules and multiplies the degree-(a,b) summand by J(a,b). -/
@[instance_reducible] def gaugeMonoidal [Finite G] {J : G → G → Rˣ} (h : IsAssociatorGauge A.associator B.associator J) :
    (A.changeForm B).functor.Monoidal := Functor.CoreMonoidal.toMonoidal {
  εIso := gaugeUnit A B J
  μIso := fun X Y => ObjectProperty.isoMk (finiteFree R G) (pairScaleIso J X.obj Y.obj)
  μIso_hom_natural_left := by
    intro X Y f Z
    apply ObjectProperty.hom_ext (finiteFree R G)
    exact (pairScaleIso_natural_left J f.hom Z.obj)
  μIso_hom_natural_right := by
    intro X Y Z f
    apply ObjectProperty.hom_ext (finiteFree R G)
    exact (pairScaleIso_natural_right J Z.obj f.hom)
  associativity := by
    intro X Y Z
    apply ObjectProperty.hom_ext (finiteFree R G)
    exact (gauge_assoc h X.obj Y.obj Z.obj)
  left_unitality := by
    intro X
    apply ObjectProperty.hom_ext (finiteFree R G)
    exact (gauge_left h X.obj)
  right_unitality := by
    intro X
    apply ObjectProperty.hom_ext (finiteFree R G)
    exact (gauge_right h X.obj) }

open IsLocalRing
variable [IsLocalRing R] [HenselianRing R (maximalIdeal R)] [Fintype G]
    {k : Type u} [Field k] (f : R →+* k) (surj : Function.Surjective f)
    (order : (Fintype.card G : k) ≠ 0)
include surj order

/-- Pointed lifting, with uniqueness for lifts on the same labeled simples. -/
theorem exists_unique_lift (C : PointedForm k G) :
    ∃ D : PointedForm R G, D.map f = C ∧
      ∀ E : PointedForm R G, E.map f = C →
        ∃ e : D.Modules ≌ E.Modules, e.functor.Linear R ∧ Nonempty e.functor.Monoidal := by
  obtain ⟨D,hD⟩ := exists_lift f surj order C
  refine ⟨D,hD,?_⟩
  intro E hE
  have gauge : IsAssociatorGauge (D.map f).associator (E.map f).associator (fun _ _ => 1) := by
    rw [hD,hE]
    intro a b c
    simp [associatorCoboundary]
  obtain ⟨_,h,_⟩ := lift_gauge f surj order D E gauge
  exact ⟨D.changeForm E,inferInstance,⟨D.gaugeMonoidal E h⟩⟩

end CatLib.PointedForm
