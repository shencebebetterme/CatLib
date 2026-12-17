/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-12 02:40:28 +08:00
-/
module

public import CatLib.FusionCategory.Pointed.PreMetricClassification
public import CatLib.CategoryTheory.Monoidal.InvertibleEquivalence

/-! # The form of the classification is the actual self-crossing form -/

@[expose] public section
noncomputable section
namespace CatLib
open CategoryTheory MonoidalCategory GradedVec AbelianThreeCocycle TwistedGradedVec
universe u v
variable {k : Type u} [Field k] [IsAlgClosed k]

namespace PointedBraiding

/-- In any graded presentation, the scalar on a homogeneous line is
the intrinsic self-crossing scalar of the corresponding invertible class. -/
theorem fusionForm_of_presentation {C : Type v} [Category.{u} C] [PointedFusionCategory k C]
    [BraidedCategory C] {G : Type u} [CommGroup G] (v : cocycles G kˣ) :
    letI := finiteUnits k C
    letI := twistedBraiding v.property
    LinearBraidedEquivalence k (Vec v) C → ∃ e : G ≃* (Skeleton C)ˣ,
      ∀ a, v.val.2 a a = (fusionForm k C).q (e a) := by
  let := finiteUnits k C
  let := twistedBraiding v.property
  intro E
  let F := E.equiv.functor
  let e := (gradingGroupEquiv v.val.1 (Laws.pentagon v.property)).trans (Units.mapEquiv (Skeleton.mulEquiv E.equiv))
  refine ⟨e, fun a => ?_⟩
  let L : Vec v := line k a
  have eq : toSkeleton (F.obj L) = (e a).val := by
    change toSkeleton (F.obj L) = Skeleton.mulEquiv E.equiv ((gradingGroupEquiv _ _ a).val)
    rw [gradingGroupEquiv_val]
    exact toSkeleton_eq_toSkeleton_iff.mpr ⟨F.mapIso (fromSkeletonToSkeletonIso _).symm⟩
  have i : Nonempty (F.obj L ≅ rep (e a)) :=
    toSkeleton_eq_toSkeleton_iff.mp (eq.trans (toSkeleton_fromSkeleton_obj _).symm)
  let : Simple (𝟙_ C) := FusionCategory.simpleUnit k
  have eval := self_spec_of_iso (split_of_isAlgClosed C k) i.some
  have source : (β_ (F.obj L) (F.obj L)).hom = (v.val.2 a a : k) • 𝟙 _ := by
    apply (cancel_mono (Functor.LaxMonoidal.μ F L L)).mp
    rw [← Functor.LaxBraided.braided, self_line, F.map_smul, F.map_id, Linear.comp_smul,
      Category.comp_id, Linear.smul_comp, Category.id_comp]
  let h := (invertible (e a)).of_iso i.some.symm
  let : Simple (F.obj L ⊗ F.obj L) := (h.tensor h).simple
  have ne : 𝟙 (F.obj L ⊗ F.obj L) ≠ 0 := fun z => Simple.not_isZero _
    ((Limits.IsZero.iff_id_eq_zero _).mpr z)
  exact Units.ext (smul_left_injective k ne (source.symm.trans eval))

end PointedBraiding
namespace PointedBraidedFusion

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
  let M : FusionModel k := ⟨G, v⟩
  let i := (classification k).functor.mapIso (isoOfEquivalence (C := M.category) (D := C) E).symm ≪≫
    (classificationOnModels (k := k)).app M
  let u : ((classification k).functor.obj C).G ≃* M.G :=
    MonoidHom.toMulEquiv i.hom.val i.inv.val (congrArg Subtype.val i.hom_inv_id) (congrArg Subtype.val i.inv_hom_id)
  exact ⟨u.trans e, fun a => (i.hom.property a).trans (t _)⟩

end PointedBraidedFusion
end CatLib
