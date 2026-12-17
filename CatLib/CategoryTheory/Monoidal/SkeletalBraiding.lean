/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-12 01:56:07 +08:00
-/
module

public import CatLib.CategoryTheory.Monoidal.SkeletalCocycle
public import CatLib.GroupTheory.AbelianThirdCohomology
public import Mathlib.CategoryTheory.Monoidal.Braided.Basic

/-! # The braiding and tensor functor of a skeletal abelian three-cocycle -/

@[expose] public section
noncomputable section
namespace CatLib.AbelianThreeCocycle
open CategoryTheory MonoidalCategory Functor.LaxMonoidal

variable {G A : Type*} [CommGroup G] [CommGroup A]

/-- The skeletal category associated to an abelian cocycle. -/
abbrev Model (v : cocycles G A) := SkeletalCocycle v.val.1 (Laws.pentagon v.property)

variable (v : cocycles G A)

/-- The two hexagons on the scalars are precisely the categorical hexagons. -/
instance braidedModel : BraidedCategory (Model v) where
  braiding X Y := CategoricalGroupModel.scalarIso
    (CategoricalGroupModel.ext (mul_comm X.degree Y.degree)) (v.val.2 X.degree Y.degree)
  braiding_naturality_right X _ _ p := by
    apply CategoricalGroupModel.Hom.ext
    simp only [CategoricalGroupModel.scalar_comp, SkeletalCocycle.scalar_whiskerLeft,
      CategoricalGroupModel.scalar_whiskerRight, CategoricalGroupModel.scalarIso_hom, p.eq, mul_comm]
  braiding_naturality_left p X := by
    apply CategoricalGroupModel.Hom.ext
    simp only [CategoricalGroupModel.scalar_comp, SkeletalCocycle.scalar_whiskerLeft,
      CategoricalGroupModel.scalar_whiskerRight, CategoricalGroupModel.scalarIso_hom, p.eq, mul_comm]
  hexagon_forward X Y Z := by
    apply CategoricalGroupModel.Hom.ext
    change v.val.1 X.degree Y.degree Z.degree * (v.val.2 X.degree (Y.degree * Z.degree) *
      v.val.1 Y.degree Z.degree X.degree) = v.val.2 X.degree Y.degree *
      (v.val.1 Y.degree X.degree Z.degree * v.val.2 X.degree Z.degree)
    simpa only [mul_comm, mul_left_comm, mul_assoc] using
      Laws.hexagon_right v.property X.degree Y.degree Z.degree
  hexagon_reverse X Y Z := by
    apply CategoricalGroupModel.Hom.ext
    change (v.val.1 X.degree Y.degree Z.degree)⁻¹ * (v.val.2 (X.degree * Y.degree) Z.degree *
      (v.val.1 Z.degree X.degree Y.degree)⁻¹) =
      v.val.2 Y.degree Z.degree * ((v.val.1 X.degree Z.degree Y.degree)⁻¹ * v.val.2 X.degree Z.degree)
    simpa only [mul_comm, mul_left_comm, mul_assoc] using
      Laws.hexagon_left v.property X.degree Y.degree Z.degree

@[simp] theorem scalar_braiding (X Y : Model v) :
    (β_ X Y).hom.scalar = v.val.2 X.degree Y.degree := rfl

/-- The tensorator interchanges the two middle factors. Its scalar gives
the cochain comparing the associator on a product of labels to the product
of the two individual associators. -/
def interchange (x y : G × G) : A :=
  (μ (tensor (Model v)) ((⟨x.1⟩, ⟨x.2⟩) : Model v × Model v)
    ((⟨y.1⟩, ⟨y.2⟩) : Model v × Model v)).scalar

theorem interchange_gauge (x y z : G × G) :
    v.val.1 x.1 y.1 z.1 * v.val.1 x.2 y.2 z.2 =
      v.val.1 (x.1*x.2) (y.1*y.2) (z.1*z.2) * associatorCoboundary (interchange v) x y z := by
  let obj (p : G × G) : Model v × Model v := (⟨p.1⟩, ⟨p.2⟩)
  have h := congrArg CategoricalGroupModel.Hom.scalar
    (Functor.LaxMonoidal.associativity (tensor (Model v)) (obj x) (obj y) (obj z))
  change interchange v x y * (interchange v (x*y) z * (v.val.1 x.1 y.1 z.1 * v.val.1 x.2 y.2 z.2)) =
    v.val.1 (x.1*x.2) (y.1*y.2) (z.1*z.2) * (interchange v y z * interchange v x (y*z)) at h
  rw [associatorCoboundary, ← mul_div_assoc, eq_div_iff_mul_eq', ← h]
  ac_rfl

end CatLib.AbelianThreeCocycle
