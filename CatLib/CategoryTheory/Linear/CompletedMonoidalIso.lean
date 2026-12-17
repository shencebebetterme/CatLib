/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-12 17:49:03 +08:00
-/
module

public import CatLib.CategoryTheory.Linear.CompletedComparison

/-! # The monoidal restriction isomorphism for the completed lift

Use the identity on each original object for the Karoubi comparison.
For the matrix comparison use the monoidal unit of the equivalence
between formal biproducts and their chosen sums.
-/

@[expose] public section
noncomputable section
namespace CatLib.AdditiveEnvelope
open CategoryTheory Idempotents Limits MonoidalCategory KaroubiTensor Functor.LaxMonoidal
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 900000

section
variable {C D : Type*} [Category* C] [Category* D] [MonoidalCategory C] [MonoidalCategory D]
  (F : C ⥤ D)

/-- Agreement of the extension on the original objects. -/
def karoubiSquare : toKaroubi C ⋙ (functorExtension₂ C D).obj F ≅ F ⋙ toKaroubi D :=
  (functorExtension₂CompWhiskeringLeftToKaroubiIso C D).app F

omit [MonoidalCategory C] [MonoidalCategory D] in
theorem square_spec (X : C) :
    Restricts ((karoubiSquare F).hom.app X) (𝟙 (F.obj X)) := by
  constructor
  · change F.map (𝟙 X) ≫ 𝟙 _ = 𝟙 _
    simp
  · exact Category.comp_id _

instance [F.Monoidal] : (karoubiSquare F).hom.IsMonoidal where
  unit := ((unit_spec F).comp ((identity (𝟙_ (Karoubi C))).map F)).comp (square_spec F _) |>.eq
    ((identity _).comp (inc (ε F))) (by simp; erw [Category.id_comp,Category.comp_id])
  tensor X Y :=
    (((tensor_spec F _ _).comp ((inclusion_spec X Y).map F)).comp (square_spec F _)).eq
      (((square_spec F X).tensor (square_spec F Y)).comp
        ((inclusion_spec _ _).comp (inc (μ F X Y)))) (by
          simp
          erw [F.map_id,id_tensorHom_id,Category.id_comp,Category.comp_id,Category.id_comp,Category.id_comp])

end

universe v
variable {C D : Type (v+1)} [Category.{v} C] [Category.{v} D]
    [Preadditive C] [Preadditive D] [MonoidalCategory C] [MonoidalCategory D]
    [MonoidalPreadditive C] [MonoidalPreadditive D] [BraidedCategory C] [BraidedCategory D]
    [HasFiniteBiproducts D] [IsIdempotentComplete D]
    (F : C ⥤ D) [F.Additive] [F.Braided]

theorem restrictionToSums_monoidal :
    letI := liftBraided F
    letI := completeBraided F
    (restrictionToSums F).hom.IsMonoidal := by
  let := liftBraided F
  let e := toKaroubiEquivalence D
  let : e.functor.Monoidal := (inferInstance : (toKaroubi D).Monoidal)
  let := e.inverseMonoidal
  exact (inferInstance : NatTrans.IsMonoidal
    ((Functor.associator (toKaroubi _) ((functorExtension₂ _ _).obj (Mat_.lift F)) e.inverse).inv ≫
      Functor.whiskerRight (karoubiSquare (Mat_.lift F)).hom e.inverse ≫
      (Functor.associator (Mat_.lift F) e.functor e.inverse).hom ≫
      Functor.whiskerLeft (Mat_.lift F) e.unitIso.inv ≫ (Mat_.lift F).rightUnitor.hom))

/-- The canonical monoidal comparison between a braided functor and
the restriction of its extension to the additive idempotent completion. -/
def completeMonoidalIso : inclusion C ⋙ complete F ≅ F :=
  Functor.associator _ _ _ ≪≫ Functor.isoWhiskerLeft _ (restrictionToSums F) ≪≫
    singletonLiftIso F

theorem completeMonoidalIso_monoidal : letI := completeBraided F
    (completeMonoidalIso F).hom.IsMonoidal := by
  let := liftBraided F
  let := completeBraided F
  let : (restrictionToSums F).hom.IsMonoidal := restrictionToSums_monoidal F
  let : (singletonLiftIso F).hom.IsMonoidal := singletonLiftIso_monoidal F
  exact (inferInstance : NatTrans.IsMonoidal
    ((Functor.associator (Mat_.embedding C) (toKaroubi _) (complete F)).hom ≫
      Functor.whiskerLeft (Mat_.embedding C) (restrictionToSums F).hom ≫
      (singletonLiftIso F).hom))

end CatLib.AdditiveEnvelope
