/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-09 19:07:31 +08:00
-/
module

public import CatLib.CategoryTheory.Semisimple.RightAdjoint
public import CatLib.FusionCategory.ClosedSimpleClasses

/-! # The part of an object supported on a fusion subcategory

The largest supported subobject represents maps from supported objects.
Rigidity makes this construction commute with tensoring on either side by
an object of the subcategory. These projection formulas also apply to
subcategories without a braiding.
-/

@[expose] public section
noncomputable section
namespace CatLib
open CategoryTheory CategoryTheory.Limits MonoidalCategory
set_option backward.isDefEq.respectTransparency false

/-- A supported subobject through which every map from a supported object factors. -/
structure SupportedPart {C : Type*} [Category* C] (P : ObjectProperty C) (X : C) where
  obj : C
  supported : P obj
  ι : obj ⟶ X
  mono : Mono ι := by infer_instance
  factors {A : C} (h : P A) (f : A ⟶ X) : ∃ g : A ⟶ obj, g ≫ ι = f

attribute [instance] SupportedPart.mono

namespace SupportedPart
variable {C : Type*} [Category* C] {P : ObjectProperty C} {X Y : C}

/-- The unique lift through the supported part. -/
def lift (p : SupportedPart P X) {A : C} (h : P A) (f : A ⟶ X) : A ⟶ p.obj :=
  (p.factors h f).choose

@[reassoc (attr := simp)] theorem lift_ι (p : SupportedPart P X) {A : C} (h : P A) (f : A ⟶ X) :
    p.lift h f ≫ p.ι = f := (p.factors h f).choose_spec

/-- An ambient isomorphism restricts to an isomorphism of the supported parts. -/
def congr (p : SupportedPart P X) (q : SupportedPart P Y) (e : X ≅ Y) : p.obj ≅ q.obj where
  hom := q.lift p.supported (p.ι ≫ e.hom)
  inv := p.lift q.supported (q.ι ≫ e.inv)
  hom_inv_id := (cancel_mono p.ι).mp (by simp)
  inv_hom_id := (cancel_mono q.ι).mp (by simp)

@[reassoc (attr := simp)] theorem congr_hom_ι (p : SupportedPart P X) (q : SupportedPart P Y)
    (e : X ≅ Y) : (p.congr q e).hom ≫ q.ι = p.ι ≫ e.hom := q.lift_ι p.supported _

end SupportedPart

namespace ClosedSimpleClasses
variable {k : Type*} [Field k] [IsAlgClosed k] {C : Type*} [Category* C] [FusionCategory k C]
  [Fintype (SimpleClass C)] (S : ClosedSimpleClasses k C)

/-- The maximal subobject with all simple constituents in the chosen subcategory. -/
def supportedPart (X : C) : SupportedPart S.property X := by
  classical
  letI := S.fusionCategory
  letI := Fintype.ofEquiv _ S.simpleEquiv.symm
  let F := S.property.ι
  let adj := SemisimpleAdjoint.exists_rightAdjoint k F
  let G := adj.choose
  let a : F ⊣ G := adj.choose_spec.some
  let c := a.counit.app X
  refine ⟨image c, S.property.prop_of_epi (factorThruImage c) (G.obj X).property, image.ι c,
    inferInstance, ?_⟩
  intro B h f
  let B' : S.Category := ⟨B, h⟩
  let g := a.homEquiv B' X f
  refine ⟨F.map g ≫ factorThruImage c, ?_⟩
  rw [Category.assoc, image.fac]
  exact (a.homEquiv B' X).symm_apply_apply f

/-- Right tensoring by a supported object preserves the universal supported subobject. -/
def supportedPartTensorRight {X U : C} (p : SupportedPart S.property X) (h : S.property U) :
    SupportedPart S.property (X ⊗ U) where
  obj := p.obj ⊗ U
  supported := ObjectProperty.prop_tensor p.supported h
  ι := p.ι ▷ U
  mono := by
    let := (tensorRightAdjunction (ᘁU) U).isRightAdjoint
    exact (tensorRight U).map_mono p.ι
  factors {A} ha f := by
    let e := tensorRightHomEquiv A (ᘁU : C) U X
    let g := p.lift (ObjectProperty.prop_tensor ha (S.leftDual_mem h)) (e.symm f)
    refine ⟨tensorRightHomEquiv A (ᘁU : C) U p.obj g, ?_⟩
    rw [← tensorRightHomEquiv_naturality, show g ≫ p.ι = e.symm f from p.lift_ι _ _]
    exact e.apply_symm_apply f

/-- Left tensoring by a supported object preserves the universal supported subobject. -/
def supportedPartTensorLeft {X U : C} (p : SupportedPart S.property X) (h : S.property U) :
    SupportedPart S.property (U ⊗ X) where
  obj := U ⊗ p.obj
  supported := ObjectProperty.prop_tensor h p.supported
  ι := U ◁ p.ι
  mono := by
    let := (tensorLeftAdjunction U Uᘁ).isRightAdjoint
    exact (tensorLeft U).map_mono p.ι
  factors {A} ha f := by
    let e := tensorLeftHomEquiv A U (Uᘁ : C) X
    let g := p.lift (ObjectProperty.prop_tensor (S.rightDual_mem h) ha) (e.symm f)
    refine ⟨tensorLeftHomEquiv A U (Uᘁ : C) p.obj g, ?_⟩
    rw [← tensorLeftHomEquiv_naturality, show g ≫ p.ι = e.symm f from p.lift_ι _ _]
    exact e.apply_symm_apply f

end ClosedSimpleClasses
end CatLib
