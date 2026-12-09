module

public import CatLib.CategoryTheory.Monoidal.RelativeCenterTensor
public import CatLib.FusionCategory.SubcategoryProjection

/-! # The center of a fusion subcategory inside the relative center

For a fusion subcategory `D ⊆ C`, the supported part of a relative central
object inherits a half-braiding in `D`. This gives the right adjoint to the
inclusion of `Z(D)` into `Z_D(C)`. The construction uses rigidity on both
sides of the inclusion.
-/

@[expose] public section
noncomputable section
open CategoryTheory CategoryTheory.MonoidalCategory
namespace CatLib
set_option backward.isDefEq.respectTransparency false

namespace RelativeCenter
variable {C : Type*} [Category* C] [MonoidalCategory C] (P : ObjectProperty C) [P.IsMonoidal]

/-- A central object of a full monoidal subcategory gives a relative central object in the ambient category. -/
def ofSubcategory : Center P.FullSubcategory ⥤ RelativeCenter P.ι where
  obj X := ⟨X.1.obj, {
    β U := P.ι.mapIso (X.2.β U)
    naturality f := congrArg InducedCategory.Hom.hom (X.2.naturality f)
    monoidal U V := by
      have h := congrArg InducedCategory.Hom.hom (X.2.monoidal U V)
      change _ ◁ 𝟙 _ ≫ _ = _ ≫ _ ≫ _ ≫ _ ≫ _ ≫ 𝟙 _ ▷ _
      simp only [whiskerLeft_id, id_whiskerRight, Category.id_comp, Category.comp_id]
      exact h }⟩
  map f := ⟨f.f.hom, fun U => congrArg InducedCategory.Hom.hom (f.comm U)⟩

end RelativeCenter

namespace ClosedSimpleClasses
variable {k : Type*} [Field k] [IsAlgClosed k] {C : Type*} [Category* C] [FusionCategory k C]
  [Fintype (SimpleClass C)] {S : ClosedSimpleClasses k C}
variable (X : RelativeCenter S.property.ι) (p : SupportedPart S.property X.1)

/-- The ambient crossing restricts to the largest supported subobject. -/
def supportedCrossing (U : S.Category) : p.obj ⊗ U.obj ≅ U.obj ⊗ p.obj :=
  (S.supportedPartTensorRight p U.property).congr (S.supportedPartTensorLeft p U.property) (X.2.β U)

@[reassoc] theorem supportedCrossing_ι (U : S.Category) :
    (supportedCrossing X p U).hom ≫ U.obj ◁ p.ι = p.ι ▷ U.obj ≫ (X.2.β U).hom :=
  SupportedPart.congr_hom_ι ..

private theorem relative_hexagon (U V : S.Category) : (X.2.β (U ⊗ V)).hom =
    (α_ _ _ _).inv ≫ (X.2.β U).hom ▷ V.obj ≫ (α_ _ _ _).hom ≫ U.obj ◁ (X.2.β V).hom ≫ (α_ _ _ _).inv := by
  have h := X.2.monoidal U V
  change X.1 ◁ 𝟙 _ ≫ _ = _ ≫ _ ≫ _ ≫ _ ≫ _ ≫ 𝟙 _ ▷ X.1 at h
  simp only [whiskerLeft_id, id_whiskerRight, Category.id_comp, Category.comp_id] at h
  exact h

/-- The supported part of a relative central object is an object of the ordinary subcategory center. -/
def supportedCenterObj : Center S.Category :=
  ⟨⟨p.obj, p.supported⟩, {
    β U := S.property.isoMk (supportedCrossing X p U)
    naturality {U V} f := by
      apply S.property.ι.map_injective
      let := (tensorLeftAdjunction V.obj V.objᘁ).isRightAdjoint
      let : Mono (V.obj ◁ p.ι) := (tensorLeft V.obj).map_mono p.ι
      apply (cancel_mono (V.obj ◁ p.ι)).mp
      change (p.obj ◁ f.hom ≫ (supportedCrossing X p V).hom) ≫ V.obj ◁ p.ι =
        ((supportedCrossing X p U).hom ≫ f.hom ▷ p.obj) ≫ V.obj ◁ p.ι
      have nat := X.2.naturality f
      change X.1 ◁ f.hom ≫ _ = _ ≫ f.hom ▷ X.1 at nat
      rw [Category.assoc, supportedCrossing_ι, whisker_exchange_assoc, nat,
        Category.assoc, ← whisker_exchange, supportedCrossing_ι_assoc]
    monoidal U V := by
      apply S.property.ι.map_injective
      let T := U.obj ⊗ V.obj
      let := (tensorLeftAdjunction T Tᘁ).isRightAdjoint
      let : Mono (T ◁ p.ι) := (tensorLeft T).map_mono p.ι
      apply (cancel_mono (T ◁ p.ι)).mp
      change (supportedCrossing X p (U ⊗ V)).hom ≫ (U.obj ⊗ V.obj) ◁ p.ι =
        ((α_ _ _ _).inv ≫ (supportedCrossing X p U).hom ▷ V.obj ≫ (α_ _ _ _).hom ≫
        U.obj ◁ (supportedCrossing X p V).hom ≫ (α_ _ _ _).inv) ≫ (U.obj ⊗ V.obj) ◁ p.ι
      erw [supportedCrossing_ι X p (U ⊗ V), relative_hexagon X U V]
      simp only [Category.assoc]
      rw [← associator_inv_naturality_right]
      erw [← whiskerLeft_comp_assoc, supportedCrossing_ι, whiskerLeft_comp]
      simp only [Category.assoc]
      erw [← associator_naturality_middle_assoc, ← comp_whiskerRight_assoc, supportedCrossing_ι,
        comp_whiskerRight, Category.assoc, ← associator_inv_naturality_left_assoc]
      rfl }⟩

/-- The inclusion of the supported part respects the relative half-braiding. -/
def supportedCenterι : (RelativeCenter.ofSubcategory S.property).obj (supportedCenterObj X p) ⟶ X :=
  ⟨p.ι, fun U => (supportedCrossing_ι X p U).symm⟩

/-- A map to the relative central object from a subcategory central object lifts uniquely
to the supported part. -/
def supportedCenterHomEquiv (A : Center S.Category) :
    ((RelativeCenter.ofSubcategory S.property).obj A ⟶ X) ≃ (A ⟶ supportedCenterObj X p) where
  toFun f := {
    f := S.property.homMk (p.lift A.1.property f.f)
    comm U := by
      apply S.property.ι.map_injective
      let := (tensorLeftAdjunction U.obj U.objᘁ).isRightAdjoint
      let : Mono (U.obj ◁ p.ι) := (tensorLeft U.obj).map_mono p.ι
      apply (cancel_mono (U.obj ◁ p.ι)).mp
      let g := p.lift A.1.property f.f
      change (g ▷ U.obj ≫ (supportedCrossing X p U).hom) ≫ U.obj ◁ p.ι =
        ((A.2.β U).hom.hom ≫ U.obj ◁ g) ≫ U.obj ◁ p.ι
      rw [Category.assoc, supportedCrossing_ι, ← comp_whiskerRight_assoc, Category.assoc,
        ← whiskerLeft_comp, show g ≫ p.ι = f.f from p.lift_ι _ _]
      exact f.comm U }
  invFun f := (RelativeCenter.ofSubcategory S.property).map f ≫ supportedCenterι X p
  left_inv f := RelativeCenter.Hom.ext (p.lift_ι A.1.property f.f)
  right_inv f := by
    apply Center.ext
    apply S.property.ι.map_injective
    apply (cancel_mono p.ι).mp
    exact p.lift_ι A.1.property (f.f.hom ≫ p.ι)

/-- The inclusion of the ordinary center of a fusion subcategory in its relative center
has a right adjoint. Its values are the maximal supported subobjects. -/
def supportedCenterAdjunction :
    Σ G : RelativeCenter S.property.ι ⥤ Center S.Category, RelativeCenter.ofSubcategory S.property ⊣ G := by
  let e (A : Center S.Category) (Y : RelativeCenter S.property.ι) :=
    supportedCenterHomEquiv Y (S.supportedPart Y.1) A
  have natural (A B : Center S.Category) (Y : RelativeCenter S.property.ι)
      (a : A ⟶ B) (b : (RelativeCenter.ofSubcategory S.property).obj B ⟶ Y) :
      e A Y ((RelativeCenter.ofSubcategory S.property).map a ≫ b) = a ≫ e B Y b := by
    apply (e A Y).symm.injective
    rw [Equiv.symm_apply_apply]
    apply RelativeCenter.Hom.ext
    change a.f.hom ≫ b.f = (a.f.hom ≫ (S.supportedPart Y.1).lift B.1.property b.f) ≫ (S.supportedPart Y.1).ι
    rw [Category.assoc, SupportedPart.lift_ι]
  exact ⟨Adjunction.rightAdjointOfEquiv e natural, Adjunction.adjunctionOfEquivRight e natural⟩

end ClosedSimpleClasses
end CatLib
