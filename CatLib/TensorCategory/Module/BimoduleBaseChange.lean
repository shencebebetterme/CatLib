/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-10 09:06:06 +08:00
-/
module

public import CatLib.TensorCategory.Condensation.TensorQuotient
public import CatLib.CategoryTheory.Monoidal.LaxTensorLift
public import Mathlib.CategoryTheory.Limits.Preserves.Shapes.Equalizers

/-! # Bimodules under change of tensor category

A lax monoidal functor sends an `(A,B)`-bimodule `M` to an
`(F(A),F(B))`-bimodule on `F(M)`. Its two actions are `F(l) ∘ μ` and
`F(r) ∘ μ`. For a strong tensor functor preserving coequalizers, this
construction preserves the relative tensor product.
-/

@[expose] public section
noncomputable section
namespace CatLib.Bimodule
open CategoryTheory MonoidalCategory Limits Functor.LaxMonoidal Functor.Monoidal
open scoped CategoryTheory.Obj
set_option backward.isDefEq.respectTransparency false
variable {C D : Type*} [Category* C] [Category* D] [MonoidalCategory C] [MonoidalCategory D]
  (F : C ⥤ D)

section Lax
variable [F.LaxMonoidal] {A B : Mon C}

/-- Transport both actions of a bimodule by the tensorator of `F`. -/
def mapObj (P : Bimod A B) : Bimod (F.mapMon.obj A) (F.mapMon.obj B) where
  X := F.obj P.X
  actLeft := μ F A.X P.X ≫ F.map P.actLeft
  actRight := μ F P.X B.X ≫ F.map P.actRight
  one_actLeft := by
    change (ε F ≫ F.map (MonObj.one (X := A.X))) ▷ _ ≫ μ F _ _ ≫ F.map _ = _
    simp [← F.map_comp]
  actRight_one := by
    change _ ◁ (ε F ≫ F.map (MonObj.one (X := B.X))) ≫ μ F _ _ ≫ F.map _ = _
    simp [← F.map_comp]
  left_assoc := by
    change (μ F _ _ ≫ F.map (MonObj.mul (X := A.X))) ▷ F.obj P.X ≫ μ F _ _ ≫ F.map P.actLeft =
      (α_ (F.obj A.X) (F.obj A.X) (F.obj P.X)).hom ≫ F.obj A.X ◁ (μ F _ _ ≫ F.map P.actLeft) ≫ μ F _ _ ≫ F.map P.actLeft
    simp only [comp_whiskerRight, whiskerLeft_comp, Category.assoc, μ_natural_left_assoc,
      μ_natural_right_assoc, ← F.map_comp, P.left_assoc]
    simp [Functor.map_comp, Functor.LaxMonoidal.associativity_assoc]
  right_assoc := by
    change F.obj P.X ◁ (μ F _ _ ≫ F.map (MonObj.mul (X := B.X))) ≫ μ F _ _ ≫ F.map P.actRight =
      (α_ (F.obj P.X) (F.obj B.X) (F.obj B.X)).inv ≫ (μ F _ _ ≫ F.map P.actRight) ▷ F.obj B.X ≫ μ F _ _ ≫ F.map P.actRight
    simp only [whiskerLeft_comp, comp_whiskerRight, Category.assoc, μ_natural_left_assoc,
      μ_natural_right_assoc, ← F.map_comp, P.right_assoc]
    simp [Functor.map_comp, ← Functor.LaxMonoidal.associativity_inv_assoc]
  middle_assoc := by
    change (μ F _ _ ≫ F.map P.actLeft) ▷ F.obj B.X ≫ μ F _ _ ≫ F.map P.actRight =
      (α_ (F.obj A.X) (F.obj P.X) (F.obj B.X)).hom ≫ F.obj A.X ◁ (μ F _ _ ≫ F.map P.actRight) ≫ μ F _ _ ≫ F.map P.actLeft
    simp only [comp_whiskerRight, whiskerLeft_comp, Category.assoc, μ_natural_left_assoc,
      μ_natural_right_assoc, ← F.map_comp, P.middle_assoc]
    simp [Functor.map_comp, Functor.LaxMonoidal.associativity_assoc]

/-- The functor `{}_A C_B → {}_{F(A)} D_{F(B)}` acts by `F(f)` on maps. -/
def map (A B : Mon C) : Bimod A B ⥤ Bimod (F.mapMon.obj A) (F.mapMon.obj B) where
  obj := mapObj F
  map {P Q} f := {
    hom := F.map f.hom
    left_act_hom := by
      change (μ F _ _ ≫ F.map _) ≫ F.map _ = _ ◁ F.map _ ≫ μ F _ _ ≫ F.map _
      rw [Category.assoc, μ_natural_right_assoc, ← F.map_comp, ← F.map_comp, f.left_act_hom]
    right_act_hom := by
      change (μ F _ _ ≫ F.map _) ≫ F.map _ = F.map _ ▷ _ ≫ μ F _ _ ≫ F.map _
      rw [Category.assoc, μ_natural_left_assoc, ← F.map_comp, ← F.map_comp, f.right_act_hom] }
  map_id P := Bimod.hom_ext _ _ (F.map_id P.X)
  map_comp f g := Bimod.hom_ext _ _ (F.map_comp f.hom g.hom)
end Lax

section Tensor
variable [F.LaxMonoidal] {A B E : Mon C} (P : Bimod A B) (Q : Bimod B E)
  [HasCoequalizers C] [∀ X : C, PreservesColimitsOfSize.{0,0} (tensorLeft X)]
  [∀ X : C, PreservesColimitsOfSize.{0,0} (tensorRight X)]
  [HasCoequalizers D] [∀ X : D, PreservesColimitsOfSize.{0,0} (tensorLeft X)]
  [∀ X : D, PreservesColimitsOfSize.{0,0} (tensorRight X)]
local notation "FP" => mapObj F P
local notation "FQ" => mapObj F Q

/-- The balanced projection `P ⊗ Q ↠ P ⊗_B Q` before forgetting either outer action. -/
abbrev tensorProjection : P.X ⊗ Q.X ⟶ (P.tensorBimod Q).X :=
  coequalizer.π (P.actRight ▷ Q.X) ((α_ P.X B.X Q.X).hom ≫ P.X ◁ Q.actLeft)

/-- The tensorator maps the parallel pair balancing over `F(B)` to
the image of the pair balancing over `B`. -/
def imageBalance :
    parallelPair ((FP).actRight ▷ (FQ).X) ((α_ (FP).X (F.obj B.X) (FQ).X).hom ≫ (FP).X ◁ (FQ).actLeft) ⟶
      parallelPair (F.map (P.actRight ▷ Q.X)) (F.map ((α_ P.X B.X Q.X).hom ≫ P.X ◁ Q.actLeft)) :=
  parallelPairHom _ _ _ _
    (μ F P.X B.X ▷ F.obj Q.X ≫ μ F (P.X ⊗ B.X) Q.X)
    (μ F P.X Q.X) (by
      change (μ F _ _ ≫ F.map P.actRight) ▷ F.obj Q.X ≫ μ F _ _ = (_ ≫ _) ≫ _
      rw [comp_whiskerRight, Category.assoc, μ_natural_left, Category.assoc]) (by
      change ((α_ (F.obj P.X) (F.obj B.X) (F.obj Q.X)).hom ≫ F.obj P.X ◁ (μ F _ _ ≫ F.map Q.actLeft)) ≫
        μ F _ _ = (μ F _ _ ▷ F.obj Q.X ≫ μ F _ _) ≫ F.map _
      rw [whiskerLeft_comp, Category.assoc, Category.assoc, μ_natural_right, F.map_comp,
        Category.assoc, Functor.LaxMonoidal.associativity_assoc])

/-- The canonical arrow on relative tensor products uses no preservation
hypothesis on the lax monoidal functor. -/
def imageTensorCarrier : ((FP).tensorBimod (FQ)).X ⟶ F.obj (P.tensorBimod Q).X :=
  colimMap (imageBalance F P Q) ≫ coequalizerComparison _ _ F

@[reassoc] theorem projection_imageTensorCarrier :
    tensorProjection (FP) (FQ) ≫ imageTensorCarrier F P Q = μ F P.X Q.X ≫ F.map (tensorProjection P Q) := by
  change colimit.ι _ WalkingParallelPair.one ≫ colimMap _ ≫ _ = _
  rw [ι_colimMap_assoc]
  change μ F P.X Q.X ≫ coequalizer.π _ _ ≫ coequalizerComparison _ _ F = _
  rw [ι_comp_coequalizerComparison]

@[reassoc] theorem tensorProjection_left :
    A.X ◁ tensorProjection P Q ≫ (P.tensorBimod Q).actLeft =
      (α_ A.X P.X Q.X).inv ≫ P.actLeft ▷ Q.X ≫ tensorProjection P Q :=
  Bimod.TensorBimod.whiskerLeft_π_actLeft P Q

@[reassoc] theorem tensorProjection_right :
    tensorProjection P Q ▷ E.X ≫ (P.tensorBimod Q).actRight =
      (α_ P.X Q.X E.X).hom ≫ P.X ◁ Q.actRight ≫ tensorProjection P Q :=
  Bimod.TensorBimod.π_tensor_id_actRight P Q

/-- The comparison `FP ⊗_{FB} FQ ⟶ F(P ⊗_B Q)` respects both outer actions. -/
def imageTensorHom : (FP).tensorBimod (FQ) ⟶ mapObj F (P.tensorBimod Q) := by
  let e := imageTensorCarrier F P Q
  refine ⟨e, ?_, ?_⟩
  · apply (cancel_epi ((tensorLeft (F.obj A.X)).map (tensorProjection (FP) (FQ)))).mp
    change F.obj A.X ◁ tensorProjection (FP) (FQ) ≫ _ ≫ e =
      F.obj A.X ◁ tensorProjection (FP) (FQ) ≫ F.obj A.X ◁ e ≫ μ F _ _ ≫ F.map _
    rw [← whiskerLeft_comp_assoc, projection_imageTensorCarrier, whiskerLeft_comp,
      Category.assoc, μ_natural_right_assoc, ← F.map_comp, tensorProjection_left, F.map_comp, F.map_comp]
    have hl : F.obj A.X ◁ tensorProjection (FP) (FQ) ≫ ((FP).tensorBimod (FQ)).actLeft ≫ e =
        (α_ (F.obj A.X) (F.obj P.X) (F.obj Q.X)).inv ≫ (FP).actLeft ▷ (FQ).X ≫ tensorProjection (FP) (FQ) ≫ e :=
      tensorProjection_left_assoc (FP) (FQ) e
    rw [hl, projection_imageTensorCarrier]
    change (α_ (F.obj A.X) (F.obj P.X) (F.obj Q.X)).inv ≫ (μ F _ _ ≫ F.map P.actLeft) ▷ F.obj Q.X ≫
      μ F _ _ ≫ _ = _
    simp only [comp_whiskerRight, Category.assoc, μ_natural_left_assoc, ← Functor.LaxMonoidal.associativity_inv_assoc]
  · apply (cancel_epi ((tensorRight (F.obj E.X)).map (tensorProjection (FP) (FQ)))).mp
    change tensorProjection (FP) (FQ) ▷ F.obj E.X ≫ _ ≫ e =
      tensorProjection (FP) (FQ) ▷ F.obj E.X ≫ e ▷ F.obj E.X ≫ μ F _ _ ≫ F.map _
    rw [← comp_whiskerRight_assoc, projection_imageTensorCarrier, comp_whiskerRight,
      Category.assoc, μ_natural_left_assoc, ← F.map_comp, tensorProjection_right, F.map_comp, F.map_comp]
    erw [tensorProjection_right_assoc, projection_imageTensorCarrier]
    change (α_ (F.obj P.X) (F.obj Q.X) (F.obj E.X)).hom ≫ F.obj P.X ◁ (μ F _ _ ≫ F.map Q.actRight) ≫
      μ F _ _ ≫ _ = _
    simp only [whiskerLeft_comp, Category.assoc, μ_natural_right_assoc, Functor.LaxMonoidal.associativity_assoc]
end Tensor

section Strong
variable [F.Monoidal] {A B E : Mon C} (P : Bimod A B) (Q : Bimod B E)
  [HasCoequalizers C] [∀ X : C, PreservesColimitsOfSize.{0,0} (tensorLeft X)]
  [∀ X : C, PreservesColimitsOfSize.{0,0} (tensorRight X)]
  [HasCoequalizers D] [∀ X : D, PreservesColimitsOfSize.{0,0} (tensorLeft X)]
  [∀ X : D, PreservesColimitsOfSize.{0,0} (tensorRight X)]
local notation "FP" => mapObj F P
local notation "FQ" => mapObj F Q

/-- Strong monoidality identifies the two pairs of balancing maps. -/
def imageBalanceIso :
    parallelPair ((FP).actRight ▷ (FQ).X) ((α_ (FP).X (F.obj B.X) (FQ).X).hom ≫ (FP).X ◁ (FQ).actLeft) ≅
      parallelPair (F.map (P.actRight ▷ Q.X)) (F.map ((α_ P.X B.X Q.X).hom ≫ P.X ◁ Q.actLeft)) := by
  letI (j : WalkingParallelPair) : IsIso ((imageBalance F P Q).app j) := by
    cases j
    · change IsIso (μ F P.X B.X ▷ F.obj Q.X ≫ μ F (P.X ⊗ B.X) Q.X)
      infer_instance
    · change IsIso (μ F P.X Q.X)
      infer_instance
  letI := NatIso.isIso_of_isIso_app (imageBalance F P Q)
  exact asIso (imageBalance F P Q)

variable [PreservesColimitsOfShape WalkingParallelPair F]

/-- The carrier comparison `FP ⊗_{FB} FQ ≅ F(P ⊗_B Q)` comes from preservation of coequalizers. -/
def imageTensorCarrierIso : ((FP).tensorBimod (FQ)).X ≅ F.obj (P.tensorBimod Q).X :=
  HasColimit.isoOfNatIso (imageBalanceIso F P Q) ≪≫ PreservesCoequalizer.iso F _ _

@[reassoc] theorem projection_imageTensorCarrierIso :
    tensorProjection (FP) (FQ) ≫ (imageTensorCarrierIso F P Q).hom = μ F P.X Q.X ≫ F.map (tensorProjection P Q) :=
  projection_imageTensorCarrier F P Q

/-- Strong base change preserves the relative tensor product. -/
def imageTensorIso : (FP).tensorBimod (FQ) ≅ mapObj F (P.tensorBimod Q) :=
  Bimod.isoOfIso (imageTensorCarrierIso F P Q)
    (imageTensorHom F P Q).left_act_hom (imageTensorHom F P Q).right_act_hom

end Strong

section End
variable [F.LaxMonoidal] (A : Mon C)
  [HasCoequalizers C] [∀ X : C, PreservesColimitsOfSize.{0,0} (tensorLeft X)]
  [∀ X : C, PreservesColimitsOfSize.{0,0} (tensorRight X)]
  [HasCoequalizers D] [∀ X : D, PreservesColimitsOfSize.{0,0} (tensorLeft X)]
  [∀ X : D, PreservesColimitsOfSize.{0,0} (tensorRight X)]
local notation "G" => map F A A
local notation "U" => Bimod.forget (F.mapMon.obj A) (B := F.mapMon.obj A)
local notation "V" => Bimod.forget A (B := A)

/-- The algebra image acts on itself by the transported regular action. -/
def mapRegularIso : 𝟙_ _ ≅ (G).obj (𝟙_ _) :=
  Bimod.isoOfIso (Iso.refl _) (by simp; rfl) (by simp; rfl)

/-- Base change of endobimodules along a lax monoidal functor is lax monoidal. -/
instance mapLaxMonoidal : (G).LaxMonoidal := by
  letI : (U).Faithful := ⟨fun h => Bimod.hom_ext _ _ h⟩
  letI (P Q : Bimod (F.mapMon.obj A) (F.mapMon.obj A)) : Epi (μ (U) P Q) :=
    inferInstanceAs (Epi (tensorProjection P Q))
  letI (P Q R : Bimod (F.mapMon.obj A) (F.mapMon.obj A)) : Epi (μ (U) P Q ▷ (U).obj R) :=
    inferInstanceAs (Epi ((tensorRight R.X).map (tensorProjection P Q)))
  letI : ((G) ⋙ U).LaxMonoidal := inferInstanceAs (((V) ⋙ F).LaxMonoidal)
  exact laxMonoidalOfComposite (G) (U) (mapRegularIso F A).hom
    (fun P Q => imageTensorHom F P Q) (by
      change (ε F ≫ F.map (MonObj.one (X := A.X))) ≫ 𝟙 _ = _
      rw [Category.comp_id]; rfl) (fun P Q => projection_imageTensorCarrier F P Q)

instance : IsIso (ε (G)) := (mapRegularIso F A).isIso_hom

end End

section StrongEnd
variable [F.Monoidal] (A : Mon C)
  [HasCoequalizers C] [∀ X : C, PreservesColimitsOfSize.{0,0} (tensorLeft X)]
  [∀ X : C, PreservesColimitsOfSize.{0,0} (tensorRight X)]
  [HasCoequalizers D] [∀ X : D, PreservesColimitsOfSize.{0,0} (tensorLeft X)]
  [∀ X : D, PreservesColimitsOfSize.{0,0} (tensorRight X)]
  [PreservesColimitsOfShape WalkingParallelPair F]
local notation "G" => map F A A
/-- A strong tensor functor preserving coequalizers induces a strong tensor
functor of endobimodule categories, with tensorator `FP ⊗_{FA} FQ ≅ F(P ⊗_A Q)`. -/
instance mapMonoidal : (G).Monoidal := by
  letI (P Q : Bimod A A) : IsIso (μ (G) P Q) := (imageTensorIso F P Q).isIso_hom
  exact Functor.Monoidal.ofLaxMonoidal _
end StrongEnd

end CatLib.Bimodule
