/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-12 02:40:28 +08:00
-/
module

public import CatLib.FusionCategory.Pointed.PreMetricClassification
public import CatLib.CategoryTheory.Monoidal.InvertibleEquivalence
public import CatLib.FusionCategory.Pointed.Braided.IntrinsicForm

/-! # The form of the classification is the actual self-crossing form -/

@[expose] public section
noncomputable section
namespace CatLib
open CategoryTheory MonoidalCategory GradedVec AbelianThreeCocycle TwistedGradedVec
universe u v
variable {k : Type u} [Field k]

namespace PointedBraiding

open PointedBraiding

/-- Identify the image of each individual line as well as its self-crossing. -/
theorem isometry_of_presentation {C : Type v} [Category* C] [PointedFusionCategory k C]
    [BraidedCategory C] {G : Type u} [CommGroup G] (v : cocycles G kˣ) :
    letI := finiteUnits k C
    letI := twistedBraiding v.property
    ∀ E : LinearBraidedEquivalence k (Vec v) C, ∃ e : G ≃* (Skeleton C)ˣ,
      (∀ a, Nonempty (E.equiv.functor.obj (line k a) ≅ rep (e a))) ∧
      ∀ a, (fusionForm k C).q (e a) = v.val.2 a a := by
  let := finiteUnits k C
  let := twistedBraiding v.property
  intro E
  let e := (gradingGroupEquiv v.val.1 (Laws.pentagon v.property)).trans
    (Units.mapEquiv (Skeleton.mulEquiv E.equiv))
  let : Finite G := Finite.of_equiv _ e.symm.toEquiv
  exact simple_isometry_of_equivalence (q := fun g => v.val.2 g g) (r := (fusionForm k C).q)
    (line_groupOfSimples v) (units_groupOfSimples k C) (self_line v) (self_fusionForm k C) E

/-- In any graded presentation, the scalar on a homogeneous line is
the intrinsic self-crossing scalar of the corresponding invertible class. -/
theorem fusionForm_of_presentation {C : Type v} [Category* C] [PointedFusionCategory k C]
    [BraidedCategory C] {G : Type u} [CommGroup G] (v : cocycles G kˣ) :
    letI := finiteUnits k C
    letI := twistedBraiding v.property
    LinearBraidedEquivalence k (Vec v) C → ∃ e : G ≃* (Skeleton C)ˣ,
      ∀ a, v.val.2 a a = (fusionForm k C).q (e a) := by
  intro E
  obtain ⟨e,_,h⟩ := isometry_of_presentation v E
  exact ⟨e,fun a => (h a).symm⟩

end PointedBraiding
namespace PointedBraidedFusion
variable [IsAlgClosed k]

/-- The group and form assigned to any category by EGNO 8.4.12 are
isometric to its group of invertible classes equipped with the scalar
of categorical self-braiding. -/
theorem classification_fusionForm (C : PointedBraidedFusion k) :
    letI := PointedBraiding.finiteUnits k C.carrier
    let T := (classification k).functor.obj C
    ∃ e : T.G ≃* (Skeleton C.carrier)ˣ,
      ∀ a, T.form.q a = (PointedBraiding.fusionForm k C.carrier).q (e a) := by
  let := PointedBraiding.finiteUnits k C.carrier
  obtain ⟨G,gp,fin,v,⟨E⟩⟩ := PointedFusionCategory.exists_braidedGradedEquivalence k C.carrier
  obtain ⟨e, t⟩ := PointedBraiding.fusionForm_of_presentation v E
  let M : AbelianThreeCocycle.FusionModel k := ⟨G, v⟩
  let i := (classification k).functor.mapIso (isoOfEquivalence (C := M.category) (D := C) E).symm ≪≫
    (classificationOnModels (k := k)).app M
  let u : ((classification k).functor.obj C).G ≃* M.G :=
    MonoidHom.toMulEquiv i.hom.val i.inv.val (congrArg Subtype.val i.hom_inv_id) (congrArg Subtype.val i.inv_hom_id)
  exact ⟨u.trans e, fun a => (i.hom.property a).trans (t _)⟩

end PointedBraidedFusion
end CatLib
