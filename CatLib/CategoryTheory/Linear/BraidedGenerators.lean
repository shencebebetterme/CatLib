/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-18 05:47:15 +08:00
-/
module

public import CatLib.CategoryTheory.Linear.GeneratorComparison
public import CatLib.CategoryTheory.Linear.MatrixBraiding

/-! # Braiding a category from additive tensor generators -/

@[expose] public section
noncomputable section
namespace CatLib.TensorGenerators
open CategoryTheory MonoidalCategory Limits Functor.LaxMonoidal Functor.Monoidal
open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000

section
variable {A B : Type*} [Category* A] [Category* B] [MonoidalCategory A] [MonoidalCategory B]

@[instance_reducible] def pullBraided (F : A ⥤ B) [F.Monoidal] [F.Full] [F.Faithful]
    [BraidedCategory B] : letI := BraidedCategory.ofFullyFaithful F
                          F.Braided := by
  letI := BraidedCategory.ofFullyFaithful F
  refine { (inferInstance : F.Monoidal) with braided := fun X Y => ?_ }
  let e := (μIso F X Y).symm ≪≫ β_ (F.obj X) (F.obj Y) ≪≫ μIso F Y X
  change (μIso F X Y).hom ≫ F.map (F.preimage e.hom) = _ ≫ (μIso F Y X).hom
  rw [F.map_preimage]
  exact Iso.hom_inv_id_assoc _ _

end

universe u
variable {k : Type u} [Field k] {H C : Type (u+1)} [Category.{u} H] [Category.{u} C]
    [Preadditive H] [Preadditive C] [Linear k H] [Linear k C]
    [MonoidalCategory H] [MonoidalCategory C] [MonoidalPreadditive H] [MonoidalPreadditive C]
    [HasFiniteBiproducts C] (J : TensorGenerators k H C)

omit [MonoidalPreadditive H] in
theorem braiding_ext (b c : BraidedCategory C) (h : ∀ X Y : H,
    @BraidedCategory.braiding C _ _ b (J.functor.obj X) (J.functor.obj Y) =
    @BraidedCategory.braiding C _ _ c (J.functor.obj X) (J.functor.obj Y)) : b = c := by
  have eq : @BraidedCategory.braiding C _ _ b = @BraidedCategory.braiding C _ _ c := by
    funext X Y
    apply Iso.ext
    apply J.map_ext (tensorRight Y)
    intro V f
    refine (@BraidedCategory.braiding_naturality_left C _ _ b _ _ f Y).trans
      (Eq.trans ?_ (@BraidedCategory.braiding_naturality_left C _ _ c _ _ f Y).symm)
    congr 1
    apply J.map_ext (tensorLeft (J.functor.obj V))
    intro W g
    exact (@BraidedCategory.braiding_naturality_right C _ _ b _ _ _ g).trans
      (by rw [h]; exact (@BraidedCategory.braiding_naturality_right C _ _ c _ _ _ g).symm)
  cases b
  cases c
  congr

/-- Cross the two sums by the permutation of matrix indices. -/
@[instance_reducible] def extendBraiding (b : BraidedCategory H) : BraidedCategory C := by
  let := J.envelope.inverseMonoidal
  exact BraidedCategory.ofFullyFaithful J.envelope.inverse

@[instance_reducible] def extensionBraided [b : BraidedCategory H] :
    letI := J.extendBraiding b
    J.functor.Braided := by
  let e := J.envelope
  let := e.inverseMonoidal
  letI := J.extendBraiding b
  let : e.inverse.Braided := pullBraided e.inverse
  let i := (Mat_.embedding H).rightUnitor.symm ≪≫
    Functor.isoWhiskerLeft (Mat_.embedding H) e.unitIso ≪≫
    (Functor.associator _ _ _).symm ≪≫ Functor.isoWhiskerRight J.restriction e.inverse
  let : i.hom.IsMonoidal :=
    (inferInstance : NatTrans.IsMonoidal ((Mat_.embedding H).rightUnitor.inv ≫
      Functor.whiskerLeft (Mat_.embedding H) e.unitIso.hom ≫
      (Functor.associator _ _ _).inv ≫ Functor.whiskerRight J.restriction.hom e.inverse))
  let : (J.functor ⋙ e.inverse).LaxBraided := Functor.LaxBraided.ofNatIso i
  refine { J.monoidal with braided := fun X Y => ?_ }
  apply e.inverse.map_injective
  apply (cancel_epi (μ e.inverse (J.functor.obj X) (J.functor.obj Y))).mp
  simp only [Functor.map_comp, Functor.LaxBraided.braided_assoc]
  have h := Functor.LaxBraided.braided (F := J.functor ⋙ e.inverse) X Y
  change (_ ≫ e.inverse.map (μ J.functor X Y)) ≫ _ = _ ≫ _ ≫ e.inverse.map (μ J.functor Y X) at h
  simpa only [Category.assoc, Functor.comp_obj, Functor.comp_map] using h

/-- Braiding equations can be checked entirely on the generating category. -/
@[instance_reducible] def restrictBraiding (b : BraidedCategory C) : BraidedCategory H := by
  let := J.ff.full
  let := J.ff.faithful
  exact BraidedCategory.ofFullyFaithful J.functor

omit [MonoidalPreadditive H] [MonoidalPreadditive C] in
theorem restrict_map (b : BraidedCategory C) (X Y : H) :
    μ J.functor X Y ≫ J.functor.map (@BraidedCategory.braiding H _ _ (J.restrictBraiding b) X Y).hom =
      (@BraidedCategory.braiding C _ _ b (J.functor.obj X) (J.functor.obj Y)).hom ≫ μ J.functor Y X := by
  let := J.ff.full
  let := J.ff.faithful
  let := J.restrictBraiding b
  let := pullBraided J.functor
  exact Functor.LaxBraided.braided (F := J.functor) X Y

theorem extend_map (b : BraidedCategory H) (X Y : H) :
    μ J.functor X Y ≫ J.functor.map (@BraidedCategory.braiding H _ _ b X Y).hom =
      (@BraidedCategory.braiding C _ _ (J.extendBraiding b) (J.functor.obj X)
        (J.functor.obj Y)).hom ≫ μ J.functor Y X := by
  let := J.extendBraiding b
  let := J.extensionBraided
  exact Functor.LaxBraided.braided (F := J.functor) X Y

/-- Restriction to generators and extension to biproducts are inverse. -/
def braidingEquiv : BraidedCategory C ≃ BraidedCategory H where
  toFun := J.restrictBraiding
  invFun := J.extendBraiding
  left_inv b := by
    apply J.braiding_ext
    intro X Y
    apply Iso.ext
    exact (cancel_mono (μ J.functor Y X)).mp
      ((J.extend_map (J.restrictBraiding b) X Y).symm.trans (J.restrict_map b X Y))
  right_inv b := by
    have eq : @BraidedCategory.braiding H _ _ (J.restrictBraiding (J.extendBraiding b)) =
        @BraidedCategory.braiding H _ _ b := by
      funext X Y
      apply Iso.ext
      exact J.ff.map_injective ((cancel_epi (μ J.functor X Y)).mp
        ((J.restrict_map (J.extendBraiding b) X Y).trans (J.extend_map b X Y).symm))
    generalize J.restrictBraiding (J.extendBraiding b) = a at *
    cases a
    cases b
    congr

end CatLib.TensorGenerators
