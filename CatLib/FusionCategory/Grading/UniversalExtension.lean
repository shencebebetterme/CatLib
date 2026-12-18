/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-19 07:16:58 +08:00
-/
module

public import CatLib.FusionCategory.Grading.UniversalInclusion
public import CatLib.FusionCategory.Grading.ImageConstituents
public import CatLib.FusionCategory.Grading.NilpotentTower
public import CatLib.FusionCategory.Grading.Strong

public import Mathlib.GroupTheory.GroupExtension.Basic

/-! # Exactness of universal grading groups for strong gradings -/

@[expose] public section
noncomputable section
namespace CatLib.ClosedSimpleClasses
open CategoryTheory MonoidalCategory Limits
open scoped Classical
attribute [local instance] Abelian.hasFiniteBiproducts
set_option maxHeartbeats 750000
set_option backward.isDefEq.respectTransparency false

variable {k C : Type*} [Field k] [IsAlgClosed k] [Category* C] [FusionCategory k C]
    [Fintype (SimpleClass C)] (S : ClosedSimpleClasses k C)
attribute [local instance] fusionCategory
local notation "U" => fusionUniversalGradingGroup k C
local notation "d" => fusionUniversalGrading k C

/-- Passing to the ambient category when forming the adjoint does not
add any objects of the subcategory. -/
theorem adjoint_underlying (X : S.Category) :
    adjointSubcategory S.property X.obj ↔ adjointSubcategory ⊤ X := by
  let R := TensorConstituents.ofFunctor k S.property.ι
  refine ⟨fun h => ?_,S.underlying_mem_adjoint⟩
  have le : S.property ≤ R.image ⊤ := by
    rw [show R.image ⊤ = S.property.ι.essImage from TensorConstituents.image_top_eq ..]
    exact fun Y hy => ⟨⟨Y,hy⟩,⟨Iso.refl _⟩⟩
  have t := R.adjoint_image_le ⊤ _ (adjointSubcategory_mono le _ h)
  have a : IsTensorSubcategory (adjointSubcategory (⊤ : ObjectProperty S.Category)) :=
    tensorSerreClosure_isTensor _
  apply (a.iff_support k X).mpr
  rintro i ⟨f,nz⟩
  let b := S.underlyingRepIso i
  have n : b.hom ≫ f.hom ≠ 0 := by
    intro z
    exact nz (ObjectProperty.hom_ext _ ((cancel_epi b.hom).mp (by rw [z]; exact (comp_zero ..).symm)))
  obtain ⟨l,hl,v,nv⟩ := t _ ⟨_,n⟩
  let : Simple l.rep.obj := S.simple_underlying _
  let : Simple ((𝟭 C).obj (S.simpleEquiv i).1.rep) := inferInstanceAs (Simple (S.simpleEquiv i).1.rep)
  let : Simple (S.property.ι.obj l.rep) := S.simple_underlying _
  let : IsIso v := isIso_of_hom_simple (show (v : (S.simpleEquiv i).1.rep ⟶ l.rep.obj) ≠ 0 from nv)
  exact a.of_iso (S.property.isoMk ((asIso v).symm ≪≫ b) : l.rep ≅ i.rep) hl

variable {G : Type*} [Group G] (γ : FusionGrading k C G) (neutral : S.property = γ.component k C 1)

include neutral in
theorem adjoint_of_strong (strong : γ.IsStrong) :
    adjointSubcategory (⊤ : ObjectProperty C) = adjointSubcategory S.property := by
  apply le_antisymm _ (adjointSubcategory_mono le_top)
  intro Y h
  have a : IsTensorSubcategory (adjointSubcategory S.property) := tensorSerreClosure_isTensor _
  apply h _ a (a.serre k)
  rintro Q ⟨X,_,s,⟨b⟩⟩
  let g := γ.degree (SimpleClass.of X)
  have hx : γ.component k C g X := by
    rintro i ⟨f,hf⟩
    let := isIso_of_hom_simple hf
    exact congrArg γ.degree (by simpa using SimpleClass.of_eq_iff.mpr ⟨asIso f⟩)
  obtain ⟨V,hv,inv⟩ := strong.invertible g⁻¹
  let := inv.isEquivalence_tensorRight
  let := (inv.pairing_isIso (Vᘁ)).2
  have m : S.property (X ⊗ V) := by
    rw [neutral]
    simpa only [mul_inv_cancel] using γ.tensor_support hx hv
  let t : (X ⊗ V) ⊗ (X ⊗ V)ᘁ ≅ X ⊗ Xᘁ :=
    whiskerLeftIso _ (rightDualTensorIso X V) ≪≫
    (α_ _ _ _).symm ≪≫ whiskerRightIso
      ((α_ X V (Vᘁ)) ≪≫ whiskerLeftIso X (asIso (η_ V (Vᘁ))).symm ≪≫ ρ_ X) _
  exact fun _ _ _ incl => incl _ ⟨X ⊗ V,m,simple_obj (tensorRight V) X,⟨b ≪≫ t.symm⟩⟩

variable [Fintype (SimpleClass S.Category)]

include neutral in
theorem universalInclusion_injective (strong : γ.IsStrong) :
    Function.Injective S.universalInclusion := by
  apply S.universalInclusion_injective_iff.mpr
  intro X
  rw [S.adjoint_of_strong γ neutral strong, S.adjoint_underlying]

include neutral in
theorem universalInclusion_range :
    S.universalInclusion.range = (γ.lift _).ker := by
  ext x
  constructor
  · rintro ⟨y,rfl⟩
    obtain ⟨i,rfl⟩ := fusionUniversalGrading_faithful k S.Category y
    rw [MonoidHom.mem_ker,S.universalInclusion_degree]
    refine (γ.lift_degree _ _).trans ((γ.component_simple_rep _ _).mp ?_)
    rw [← neutral]
    exact (S.simple_rep _).mpr (S.simpleEquiv i).property
  · intro h
    obtain ⟨i,rfl⟩ := fusionUniversalGrading_faithful k C x
    have hi : γ.degree i = 1 := (γ.lift_degree _ i).symm.trans h
    have m : S.mem i := (S.simple_rep i).mp (by rw [neutral]; exact (γ.component_simple_rep _ _).mpr hi)
    obtain ⟨j,hj⟩ := S.simpleEquiv.surjective ⟨i,m⟩
    exact ⟨(fusionUniversalGrading k S.Category).degree j,
      (S.universalInclusion_degree j).trans (congrArg (d).degree (congrArg Subtype.val hj))⟩


/-- Multiplicative representatives of degrees split the quotient onto G.
Only isomorphisms on products are needed. -/
theorem split_universal (V : G → C) [∀ g, Simple (V g)]
    (deg : ∀ g, γ.component k C g (V g))
    (mul : ∀ g h, Nonempty (V g ⊗ V h ≅ V (g*h))) :
    ∃ σ : G →* U, ∀ g, γ.lift _ (σ g) = g := by
  let i (g : G) := SimpleClass.of (V g)
  let b (g : G) : (i g).rep ≅ V g := SimpleClass.repOfIso _
  let f (g : G) := (d).degree (i g)
  have prod (g h : G) : f (g*h) = f g * f h := by
    apply (d).mul_degree
    apply (fusion_coeff_ne_zero_iff k _ _ _).mpr
    let a := b (g*h) ≪≫ (mul g h).some.symm ≪≫ ((b g).symm ⊗ᵢ (b h).symm)
    exact ⟨a.hom,fun e => Simple.not_isZero _ (IsZero.of_mono_eq_zero _ e)⟩
  refine ⟨MonoidHom.mk' f prod,fun g => (γ.lift_degree _ (i g)).trans ?_⟩
  exact deg g _ ⟨(b g).hom,fun e => Simple.not_isZero _ (IsZero.of_mono_eq_zero _ e)⟩


include neutral in
/-- The exact sequence, allowing a different presentation of the kernel. -/
theorem split_extension {N : Type*} [Group N]
    (e : fusionUniversalGradingGroup k S.Category ≃* N)
    (V : G → C) [∀ g, Simple (V g)] (inv : ∀ g, IsTensorInvertible (V g))
    (deg : ∀ g, γ.component k C g (V g))
    (mul : ∀ g h, Nonempty (V g ⊗ V h ≅ V (g*h))) :
    ∃ E : GroupExtension N U G, E.rightHom = γ.lift _ ∧ Nonempty E.Splitting := by
  obtain ⟨σ,hσ⟩ := split_universal γ V deg mul
  have strong := γ.strong_iff.mpr fun g => ⟨V g,deg g,inv g⟩
  let E : GroupExtension N U G := {
    inl := S.universalInclusion.comp e.symm.toMonoidHom
    rightHom := γ.lift _
    inl_injective := (S.universalInclusion_injective γ neutral strong).comp e.symm.injective
    range_inl_eq_ker_rightHom := by
      rw [← S.universalInclusion_range γ neutral]
      ext x
      exact ⟨fun ⟨y,h⟩ => ⟨e.symm y,h⟩, fun ⟨y,h⟩ => ⟨e y,by simpa using h⟩⟩
    rightHom_surjective := fun g => ⟨σ g,hσ g⟩ }
  exact ⟨E,rfl,⟨{ toMonoidHom := σ, rightInverse_rightHom := hσ }⟩⟩

end CatLib.ClosedSimpleClasses
