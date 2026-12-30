/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-10 03:00:21 +08:00
-/
module

public import CatLib.FusionCategory.Dimension.Embedding
public import CatLib.FusionCategory.TensorClosedSimples
import CatLib.CategoryTheory.Semisimple.EssentialImage

/-! # Essential images of fully faithful fusion functors

A fully faithful additive tensor functor identifies the source with the
fusion subcategory on its simple images. In particular its image has the
same global Frobenius–Perron dimension as its source.
-/

@[expose] public section
noncomputable section
namespace CatLib.FusionImage
open CategoryTheory MonoidalCategory Limits
open scoped Classical
set_option backward.isDefEq.respectTransparency false
attribute [local instance] Abelian.hasFiniteBiproducts
variable (k : Type*) [Field k] [IsAlgClosed k] {C D : Type*} [Category* C] [Category* D]
  [FusionCategory k C] [FusionCategory k D] (F : C ⥤ D) (ff : F.FullyFaithful)

include ff in
omit [IsAlgClosed k] in
/-- Full faithfulness preserves simple objects in a semisimple target. -/
theorem simple (X : C) [Simple X] : Simple (F.obj X) := by
  let := ff.full
  let := ff.faithful
  exact HasSimpleBiproduct.simple_obj_of_full F
    ((hasSimpleBiproduct_iff _).mpr (IsMultifusionCategory.semisimple (k := k) _))

include ff in
omit [IsAlgClosed k] in
/-- Simplicity of the image implies simplicity in the source. -/
theorem reflect_simple (X : C) [Simple (F.obj X)] : Simple X := by
  let := ff.full
  let := ff.faithful
  exact simple_of_faithful_obj F X

include ff in
omit [IsAlgClosed k] in
/-- Every simple constituent of `FX` lies in the essential image. -/
theorem constituent {X : C} {T : D} [Simple T] (p : T ⟶ F.obj X) (hp : p ≠ 0) : F.essImage T :=
  (IsMultifusionCategory.semisimple (k := k) (F.obj X)).simple_mem_essImage ff
    (F.obj_mem_essImage X) hp

variable [F.Monoidal]

/-- The fusion subcategory on labels `i` for which `i.rep ≅ F(X)` for some `X`. -/
def classes : ClosedSimpleClasses k D := ClosedSimpleClasses.ofTensorClosed k
  (fun i => F.essImage i.rep)
  ⟨𝟙_ C, ⟨(Functor.Monoidal.εIso F).symm ≪≫ (fusionUnitClassRepIso k).symm⟩⟩ (by
    rintro i j l ⟨X,⟨s⟩⟩ ⟨Y,⟨t⟩⟩ nz
    obtain ⟨p,hp⟩ := Module.finrank_pos_iff_exists_ne_zero.mp (Nat.pos_of_ne_zero nz)
    let e := asIso (s.inv ⊗ₘ t.inv) ≪≫ Functor.Monoidal.μIso F X Y
    apply constituent k F ff (p ≫ e.hom)
    intro z
    exact hp ((cancel_mono e.hom).mp (z.trans zero_comp.symm)))

variable [F.Additive]

/-- Objects supported on image labels are precisely the essential image of `F`. -/
theorem property (Z : D) : (classes k F ff).property Z ↔ F.essImage Z := by
  rw [(IsMultifusionCategory.semisimple (k := k) Z).mem_essImage_iff_simple_lifts ff]
  constructor
  · rintro h Y s ⟨f,hf⟩
    let e := SimpleClass.repOfIso Y
    exact F.essImage.prop_of_iso e (h (SimpleClass.of Y) ⟨e.hom ≫ f,fun z =>
      hf ((cancel_epi e.hom).mp (z.trans comp_zero.symm))⟩)
  · exact fun h i => h i.rep inferInstance

/-- `FPdim(im F) = FPdim(C)` for the full fusion image of an additive tensor embedding. -/
theorem fpDim [Fintype (SimpleClass C)] [Fintype (SimpleClass D)] :
    (classes k F ff).fpDim = fusionGlobalFPDim (C := C) k := by
  rw [← ClosedSimpleClasses.fpDim_top]
  apply ClosedSimpleClasses.fpDim_eq_of_embedding _ _ F ff (fun i => simple k F ff i.rep)
  · intro X
    rw [property]
    simp [F.obj_mem_essImage]
  · exact fun Z h => (property k F ff Z).mp h

end CatLib.FusionImage
