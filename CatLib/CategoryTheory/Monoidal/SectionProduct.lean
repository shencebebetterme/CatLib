/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-27 14:03:01 +08:00
-/
module

public import Mathlib.CategoryTheory.Monoidal.NaturalTransformation

/-!
# Comparing products along a section

For a functor `J : C ⥤ Z` and compatible actions on its two sides, trivializations
`A ⋙ J ⋙ T ≅ J` determine comparisons on the image of `J`. The action on `C` composes
in reverse order. Precomposition is fully faithful, so the comparison is forced by
its components there. Monoidality, associativity, both unit laws and naturality follow
from the corresponding properties of the action and the trivializations.
-/

@[expose] public section
noncomputable section

open CategoryTheory CategoryTheory.Functor CategoryTheory.MonoidalCategory

namespace CatLib

open CategoryTheory.Functor.LaxMonoidal

/-- A strong monoidal essentially surjective functor reflects monoidality
of natural transformations by precomposition. -/
theorem isMonoidal_of_whiskerLeft {A C Z : Type*} [Category* A] [Category* C] [Category* Z]
    [MonoidalCategory A] [MonoidalCategory C] [MonoidalCategory Z]
    (U : A ⥤ C) [U.Monoidal] [U.EssSurj]
    {F G : C ⥤ Z} [F.LaxMonoidal] [G.LaxMonoidal] (τ : F ⟶ G)
    (h : (whiskerLeft U τ).IsMonoidal) : τ.IsMonoidal where
  unit := by
    have e := h.unit
    rw [comp_ε, comp_ε, Category.assoc, whiskerLeft_app, τ.naturality,
      ← Category.assoc, cancel_mono] at e
    exact e
  tensor X Y := by
    let i := U.objObjPreimageIso X
    let j := U.objObjPreimageIso Y
    apply (cancel_epi (F.map i.hom ⊗ₘ F.map j.hom)).mp
    have e := h.tensor (U.objPreimage X) (U.objPreimage Y)
    rw [comp_μ, comp_μ, Category.assoc, whiskerLeft_app, τ.naturality,
      ← Category.assoc, ← Category.assoc, cancel_mono] at e
    rw [μ_natural_assoc, τ.naturality, reassoc_of% e, tensorHom_comp_tensorHom_assoc,
      τ.naturality, τ.naturality, ← tensorHom_comp_tensorHom_assoc, μ_natural]
    rfl

end CatLib

namespace CategoryTheory.SectionProduct

variable {C Z : Type*} [Category* C] [Category* Z] (J : C ⥤ Z)
  {AM AN AP : C ⥤ C} {TM TN TP : Z ⥤ Z}
  (tM : AM ⋙ J ⋙ TM ≅ J) (tN : AN ⋙ J ⋙ TN ≅ J) (tP : AP ⋙ J ⋙ TP ≅ J)
  (μ : AN ⋙ AM ≅ AP)

/-- Compose two trivializations in the order dictated by the two actions. -/
def iterated : (AN ⋙ AM) ⋙ J ⋙ TM ⋙ TN ≅ J :=
  Functor.associator AN AM _ ≪≫
    isoWhiskerLeft AN (isoWhiskerLeft AM (Functor.associator J TM TN).symm ≪≫
      (Functor.associator AM (J ⋙ TM) TN).symm ≪≫ isoWhiskerRight tM TN) ≪≫ tN

/-- Trivialize the product after applying its multiplication comparison on the source. -/
def productIso : (AN ⋙ AM) ⋙ J ⋙ TP ≅ J :=
  isoWhiskerRight μ (J ⋙ TP) ≪≫ tP

variable [AM.IsEquivalence] [AN.IsEquivalence]

/-- The comparison between iterated action and action of a product, on the section. -/
def comparison : J ⋙ TM ⋙ TN ≅ J ⋙ TP :=
  ((whiskeringLeft C C Z).obj (AN ⋙ AM)).preimageIso
    (iterated J tM tN ≪≫ (productIso J tP μ).symm)

private theorem whisker_comparison :
    whiskerLeft (AN ⋙ AM) (comparison J tM tN tP μ).hom =
      (iterated J tM tN).hom ≫ (productIso J tP μ).inv :=
  ((whiskeringLeft C C Z).obj (AN ⋙ AM)).map_preimage _

instance [MonoidalCategory C] [MonoidalCategory Z] [J.Monoidal]
    [AM.Monoidal] [AN.Monoidal] [AP.Monoidal] [TM.Monoidal] [TN.Monoidal] [TP.Monoidal]
    [tM.hom.IsMonoidal] [tN.hom.IsMonoidal] [tP.hom.IsMonoidal] [μ.hom.IsMonoidal] :
    (comparison J tM tN tP μ).hom.IsMonoidal := by
  apply CatLib.isMonoidal_of_whiskerLeft (AN ⋙ AM)
  rw [whisker_comparison]
  have : (iterated J tM tN).hom.IsMonoidal := by
    simp only [iterated, Iso.trans_hom, isoWhiskerLeft_hom, isoWhiskerRight_hom, Iso.symm_hom]
    infer_instance
  have : (productIso J tP μ).hom.IsMonoidal := by
    simp only [productIso, Iso.trans_hom, isoWhiskerRight_hom]
    infer_instance
  infer_instance

/-- The component equation characterizing the comparison. -/
@[reassoc]
theorem comparison_spec (X : C) :
    (comparison J tM tN tP μ).hom.app (AM.obj (AN.obj X)) ≫
      TP.map (J.map (μ.hom.app X)) ≫ tP.hom.app X =
    TN.map (tM.hom.app (AN.obj X)) ≫ tN.hom.app X := by
  have h := NatTrans.congr_app (whisker_comparison J tM tN tP μ) X
  have e := congrArg (fun f => f ≫ (productIso J tP μ).hom.app X) h
  rw [NatTrans.comp_app, Category.assoc, Iso.inv_hom_id_app, Category.comp_id] at e
  simpa [productIso, iterated] using e

/-- Uniqueness holds already among natural isomorphisms. -/
theorem comparison_unique (v : J ⋙ TM ⋙ TN ≅ J ⋙ TP)
    (h : ∀ X, v.hom.app (AM.obj (AN.obj X)) ≫
      TP.map (J.map (μ.hom.app X)) ≫ tP.hom.app X =
      TN.map (tM.hom.app (AN.obj X)) ≫ tN.hom.app X) :
    v = comparison J tM tN tP μ := by
  apply Iso.ext
  apply ((whiskeringLeft C C Z).obj (AN ⋙ AM)).map_injective
  refine NatTrans.ext (funext fun X => ?_)
  apply (cancel_mono (TP.map (J.map (μ.hom.app X)) ≫ tP.hom.app X)).mp
  exact (h X).trans (comparison_spec J tM tN tP μ X).symm

/-- A comparison extended off the image of `J` satisfies the same component equation. -/
@[reassoc]
theorem extension_spec (v : TM ⋙ TN ≅ TP)
    (h : ∀ X, v.hom.app (J.obj X) = (comparison J tM tN tP μ).hom.app X) (X : C) :
    v.hom.app (J.obj (AM.obj (AN.obj X))) ≫ TP.map (J.map (μ.hom.app X)) ≫ tP.hom.app X =
      TN.map (tM.hom.app (AN.obj X)) ≫ tN.hom.app X := by
  rw [h, comparison_spec]

section Transport

variable {AM' : C ⥤ C} {TM' : Z ⥤ Z} (tM' : AM' ⋙ J ⋙ TM' ≅ J)

omit [AM.IsEquivalence] in
/-- Transport the compatibility of a pair of arrows along any map into an object of the form `AM.obj X`. -/
private theorem mapped_compatibility (ηM : AM ≅ AM') (αM : TM ≅ TM')
    (hM : ∀ X, αM.hom.app (J.obj (AM.obj X)) ≫ TM'.map (J.map (ηM.hom.app X)) ≫
      tM'.hom.app X = tM.hom.app X) (X : C) {Y : C} (d : Y ⟶ AM.obj X) :
    αM.hom.app (J.obj Y) ≫ TM'.map (J.map (d ≫ ηM.hom.app X)) ≫ tM'.hom.app X =
      TM.map (J.map d) ≫ tM.hom.app X := by
  rw [J.map_comp, TM'.map_comp_assoc, ← αM.hom.naturality_assoc, hM]

/-- Transport the comparison equation along any map into an iterated action. -/
private theorem mapped_comparison (v : TM ⋙ TN ≅ TP)
    (h : ∀ X, v.hom.app (J.obj X) = (comparison J tM tN tP μ).hom.app X)
    (X : C) {Y : C} (d : Y ⟶ AM.obj (AN.obj X)) :
    v.hom.app (J.obj Y) ≫ TP.map (J.map (d ≫ μ.hom.app X)) ≫ tP.hom.app X =
      TN.map (TM.map (J.map d) ≫ tM.hom.app (AN.obj X)) ≫ tN.hom.app X := by
  rw [J.map_comp, TP.map_comp_assoc, ← v.hom.naturality_assoc,
    extension_spec J tM tN tP μ v h, TN.map_comp_assoc]
  rfl

end Transport

private theorem eq_on_section (U : C ⥤ C) [U.IsEquivalence] {F G : Z ⥤ Z}
    (v w : F ⟶ G) (Y : C) (h : ∀ X, v.app (J.obj (U.obj X)) = w.app (J.obj (U.obj X))) :
    v.app (J.obj Y) = w.app (J.obj Y) := by
  suffices whiskerLeft J v = whiskerLeft J w from NatTrans.congr_app this Y
  exact ((whiskeringLeft C C Z).obj U).map_injective (NatTrans.ext (funext h))

section Associativity

variable {AL AQ AR AS : C ⥤ C} {TL TQ TR TS : Z ⥤ Z}
  (tL : AL ⋙ J ⋙ TL ≅ J) (tQ : AQ ⋙ J ⋙ TQ ≅ J)
  (tR : AR ⋙ J ⋙ TR ≅ J) (tS : AS ⋙ J ⋙ TS ≅ J)
  (μMN : AN ⋙ AM ≅ AP) (μPL : AL ⋙ AP ≅ AR) (μNL : AL ⋙ AN ≅ AQ) (μMQ : AQ ⋙ AM ≅ AS)
  (vMN : TM ⋙ TN ≅ TP) (vPL : TP ⋙ TL ≅ TR) (vNL : TN ⋙ TL ≅ TQ) (vMQ : TM ⋙ TQ ≅ TS)
  (η : AR ≅ AS) (α : TR ≅ TS)
  [AL.IsEquivalence] [AP.IsEquivalence] [AQ.IsEquivalence]

/-- Associativity on the section for extensions of the four binary comparisons.
Here `P = MN`, `Q = NL`, `R = (MN)L` and `S = M(NL)`. The associators `η` and `α`
are required to respect multiplication and the trivializations, respectively. -/
theorem comparison_assoc
    (hMN : ∀ X, vMN.hom.app (J.obj X) = (comparison J tM tN tP μMN).hom.app X)
    (hPL : ∀ X, vPL.hom.app (J.obj X) = (comparison J tP tL tR μPL).hom.app X)
    (hNL : ∀ X, vNL.hom.app (J.obj X) = (comparison J tN tL tQ μNL).hom.app X)
    (hMQ : ∀ X, vMQ.hom.app (J.obj X) = (comparison J tM tQ tS μMQ).hom.app X)
    (hμ : ∀ X, μMN.hom.app (AL.obj X) ≫ μPL.hom.app X ≫ η.hom.app X =
      AM.map (μNL.hom.app X) ≫ μMQ.hom.app X)
    (hα : ∀ X, α.hom.app (J.obj (AR.obj X)) ≫ TS.map (J.map (η.hom.app X)) ≫
      tS.hom.app X = tR.hom.app X) (Y : C) :
    TL.map (vMN.hom.app (J.obj Y)) ≫ vPL.hom.app (J.obj Y) ≫ α.hom.app (J.obj Y) =
      vNL.hom.app (TM.obj (J.obj Y)) ≫ vMQ.hom.app (J.obj Y) := by
  refine eq_on_section J (AL ⋙ AN ⋙ AM) (whiskerRight vMN.hom TL ≫ vPL.hom ≫ α.hom)
    (whiskerLeft TM vNL.hom ≫ vMQ.hom) Y fun X => ?_
  apply (cancel_mono (TS.map (J.map (μMN.hom.app (AL.obj X) ≫ μPL.hom.app X ≫ η.hom.app X)) ≫
    tS.hom.app X)).mp
  simp only [whiskerLeft_app, whiskerRight_app, NatTrans.comp_app,
    Functor.comp_obj, Category.assoc]
  trans TL.map (TN.map (tM.hom.app (AN.obj (AL.obj X)))) ≫
    TL.map (tN.hom.app (AL.obj X)) ≫ tL.hom.app X
  · rw [← Category.assoc (μMN.hom.app _), mapped_compatibility J tR tS η α hα,
      mapped_comparison J tP tL tR μPL vPL hPL, ← TL.map_comp_assoc,
      extension_spec J tM tN tP μMN vMN hMN, TL.map_comp_assoc]
  · have e := tM.hom.naturality (μNL.hom.app X)
    simp only [Functor.comp_map, Functor.comp_obj] at e
    rw [hμ, mapped_comparison J tM tQ tS μMQ vMQ hMQ, e, TQ.map_comp_assoc,
      ← vNL.hom.naturality_assoc, extension_spec J tN tL tQ μNL vNL hNL]
    rfl

end Associativity

section Unit

variable {AI : C ⥤ C} {TI : Z ⥤ Z} (tI : AI ⋙ J ⋙ TI ≅ J) (ε : 𝟭 C ≅ AI)

/-- The comparison for the tensor unit, restricted to the section. -/
def unit : J ⋙ TI ≅ J :=
  (J ⋙ TI).leftUnitor.symm ≪≫ isoWhiskerRight ε (J ⋙ TI) ≪≫ tI

instance [MonoidalCategory C] [MonoidalCategory Z] [J.Monoidal] [AI.Monoidal] [TI.Monoidal]
    [tI.hom.IsMonoidal] [ε.hom.IsMonoidal] : (unit J tI ε).hom.IsMonoidal := by
  simp only [unit, Iso.trans_hom, isoWhiskerRight_hom, Iso.symm_hom]
  infer_instance

@[reassoc]
theorem unit_spec (X : C) :
    (unit J tI ε).hom.app X = TI.map (J.map (ε.hom.app X)) ≫ tI.hom.app X := by
  simp [unit]

variable {AQ : C ⥤ C} {TQ : Z ⥤ Z} (tQ : AQ ⋙ J ⋙ TQ ≅ J)

/-- A unitor diagram, before substituting the left or right unit axiom. -/
private theorem comparison_unitor (v : TM ⋙ TN ≅ TP)
    (h : ∀ X, v.hom.app (J.obj X) = (comparison J tM tN tP μ).hom.app X)
    (ηU : AP ≅ AQ) (αU : TP ≅ TQ)
    (hU : ∀ X, αU.hom.app (J.obj (AP.obj X)) ≫ TQ.map (J.map (ηU.hom.app X)) ≫
      tQ.hom.app X = tP.hom.app X)
    (X : C) (d : AQ.obj X ⟶ AM.obj (AN.obj X))
    (hd : d ≫ μ.hom.app X ≫ ηU.hom.app X = 𝟙 (AQ.obj X)) :
    v.hom.app (J.obj (AQ.obj X)) ≫ αU.hom.app (J.obj (AQ.obj X)) ≫ tQ.hom.app X =
      TN.map (TM.map (J.map d) ≫ tM.hom.app (AN.obj X)) ≫ tN.hom.app X := by
  rw [← mapped_comparison J tM tN tP μ v h, ← mapped_compatibility J tP tQ ηU αU hU,
    Category.assoc d, hd, J.map_id, TQ.map_id, Category.id_comp]

variable [AI.IsEquivalence] (αI : TI ≅ 𝟭 Z)

/-- The left unit law for an extension of the comparison. -/
theorem comparison_leftUnit (μIM : AM ⋙ AI ≅ AP) (vIM : TI ⋙ TM ≅ TP)
    (ηL : AP ≅ AM) (αL : TP ≅ TM)
    (hI : ∀ X, αI.hom.app (J.obj X) = (unit J tI ε).hom.app X)
    (hIM : ∀ X, vIM.hom.app (J.obj X) = (comparison J tI tM tP μIM).hom.app X)
    (hμ : ∀ X, ε.hom.app (AM.obj X) ≫ μIM.hom.app X ≫ ηL.hom.app X = 𝟙 _)
    (hL : ∀ X, αL.hom.app (J.obj (AP.obj X)) ≫ TM.map (J.map (ηL.hom.app X)) ≫
      tM.hom.app X = tP.hom.app X) (Y : C) :
    vIM.hom.app (J.obj Y) ≫ αL.hom.app (J.obj Y) = TM.map (αI.hom.app (J.obj Y)) := by
  refine eq_on_section J AM (vIM.hom ≫ αL.hom) (whiskerRight αI.hom TM) Y fun X => ?_
  apply (cancel_mono (tM.hom.app X)).mp
  simp only [whiskerRight_app, NatTrans.comp_app,
    Category.assoc, hI, unit_spec]
  exact comparison_unitor J tI tM tP μIM tM vIM hIM ηL αL hL X _ (hμ X)

/-- The right unit law. The unit comparison is evaluated off the image of the section. -/
theorem comparison_rightUnit (μMI : AI ⋙ AM ≅ AP) (vMI : TM ⋙ TI ≅ TP)
    (ηR : AP ≅ AM) (αR : TP ≅ TM)
    (hI : ∀ X, αI.hom.app (J.obj X) = (unit J tI ε).hom.app X)
    (hMI : ∀ X, vMI.hom.app (J.obj X) = (comparison J tM tI tP μMI).hom.app X)
    (hμ : ∀ X, AM.map (ε.hom.app X) ≫ μMI.hom.app X ≫ ηR.hom.app X = 𝟙 _)
    (hR : ∀ X, αR.hom.app (J.obj (AP.obj X)) ≫ TM.map (J.map (ηR.hom.app X)) ≫
      tM.hom.app X = tP.hom.app X) (Y : C) :
    vMI.hom.app (J.obj Y) ≫ αR.hom.app (J.obj Y) = αI.hom.app (TM.obj (J.obj Y)) := by
  refine eq_on_section J AM (vMI.hom ≫ αR.hom) (whiskerLeft TM αI.hom) Y fun X => ?_
  apply (cancel_mono (tM.hom.app X)).mp
  simp only [whiskerLeft_app, NatTrans.comp_app, Category.assoc]
  have e := tM.hom.naturality (ε.hom.app X)
  simp only [Functor.comp_map, Functor.comp_obj, Functor.id_obj] at e
  rw [comparison_unitor J tM tI tP μMI tM vMI hMI ηR αR hR X _ (hμ X),
    e, TI.map_comp_assoc, ← unit_spec, ← hI, αI.hom.naturality]
  rfl

end Unit

section Naturality

variable {AM' AN' AP' : C ⥤ C} {TM' TN' TP' : Z ⥤ Z}
  (tM' : AM' ⋙ J ⋙ TM' ≅ J) (tN' : AN' ⋙ J ⋙ TN' ≅ J) (tP' : AP' ⋙ J ⋙ TP' ≅ J)
  (μ' : AN' ⋙ AM' ≅ AP') [AM'.IsEquivalence] [AN'.IsEquivalence]

/-- Naturality of comparisons for a pair of arrows and their tensor product.
The first two arrows on the left are the components of the horizontal composite
of `αM` and `αN`. -/
theorem comparison_natural (v : TM ⋙ TN ≅ TP) (v' : TM' ⋙ TN' ≅ TP')
    (ηM : AM ≅ AM') (ηN : AN ≅ AN') (ηP : AP ≅ AP')
    (αM : TM ≅ TM') (αN : TN ≅ TN') (αP : TP ≅ TP')
    (h : ∀ X, v.hom.app (J.obj X) = (comparison J tM tN tP μ).hom.app X)
    (h' : ∀ X, v'.hom.app (J.obj X) = (comparison J tM' tN' tP' μ').hom.app X)
    (hμ : ∀ X, AM.map (ηN.hom.app X) ≫ ηM.hom.app (AN'.obj X) ≫ μ'.hom.app X =
      μ.hom.app X ≫ ηP.hom.app X)
    (hM : ∀ X, αM.hom.app (J.obj (AM.obj X)) ≫ TM'.map (J.map (ηM.hom.app X)) ≫
      tM'.hom.app X = tM.hom.app X)
    (hN : ∀ X, αN.hom.app (J.obj (AN.obj X)) ≫ TN'.map (J.map (ηN.hom.app X)) ≫
      tN'.hom.app X = tN.hom.app X)
    (hP : ∀ X, αP.hom.app (J.obj (AP.obj X)) ≫ TP'.map (J.map (ηP.hom.app X)) ≫
      tP'.hom.app X = tP.hom.app X) (Y : C) :
    αN.hom.app (TM.obj (J.obj Y)) ≫ TN'.map (αM.hom.app (J.obj Y)) ≫ v'.hom.app (J.obj Y) =
      v.hom.app (J.obj Y) ≫ αP.hom.app (J.obj Y) := by
  refine eq_on_section J (AN ⋙ AM)
    (whiskerLeft TM αN.hom ≫ whiskerRight αM.hom TN' ≫ v'.hom)
    (v.hom ≫ αP.hom) Y fun X => ?_
  apply (cancel_mono (TP'.map (J.map (μ.hom.app X ≫ ηP.hom.app X)) ≫ tP'.hom.app X)).mp
  simp only [whiskerLeft_app, NatTrans.comp_app, whiskerRight_app,
    Functor.comp_obj, Category.assoc]
  rw [mapped_compatibility J tP tP' ηP αP hP, extension_spec J tM tN tP μ v h,
    ← hμ, ← Category.assoc (AM.map _), mapped_comparison J tM' tN' tP' μ' v' h',
    ← TN'.map_comp_assoc, mapped_compatibility J tM tM' ηM αM hM]
  have e := tM.hom.naturality (ηN.hom.app X)
  simp only [Functor.comp_map, Functor.comp_obj] at e
  rw [e, TN'.map_comp_assoc, ← αN.hom.naturality_assoc, hN]

end Naturality

end CategoryTheory.SectionProduct
