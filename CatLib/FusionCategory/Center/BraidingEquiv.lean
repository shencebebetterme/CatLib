/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-17 23:47:38 +08:00
-/
module

public import CatLib.FusionCategory.Center.Transversality
public import CatLib.FusionCategory.Center.LagrangianRank
public import CatLib.TensorCategory.Braided.Twist

/-! # Nikshych's braiding classification by transverse subcategories -/

@[expose] public section
noncomputable section
namespace CatLib.FusionCenter
open CategoryTheory MonoidalCategory Limits TensorIdentityAut
open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000
attribute [local instance] centerRigid Abelian.hasFiniteBiproducts
variable (k : Type*) [Field k] [IsAlgClosed k] [CharZero k] {C : Type*} [Category* C]
  [FusionCategory k C] [Fintype (SimpleClass C)]
local notation "ZC" => Center C
local notation "A" => centralInductionObj k (𝟙_ C)
attribute [local instance] FusionCategory.center
variable [Fintype (SimpleClass (Center C))]
local notation "Sub" => ClosedSimpleClasses k (Center C)

/-- The target of the correspondence in Theorem 3.2. -/
abbrev TransverseSubcategory (k : Type*) [Field k] [IsAlgClosed k] [CharZero k]
    (C : Type*) [Category* C] [FusionCategory k C] [Fintype (SimpleClass C)]
    [Fintype (SimpleClass (Center C))] :=
  {S : ClosedSimpleClasses k (Center C) //
    Transversal k S.property (centralInductionObj k (𝟙_ C)) ∧
      S.fpDim = fusionGlobalFPDim (C := C) k}

/-- The forgetful functor restricted to the given subcategory is an equivalence. -/
theorem forget_equivalence (S : Sub) (tr : Transversal k S.property (A))
    (d : S.fpDim = fusionGlobalFPDim (C := C) k) :
    (S.property.ι ⋙ Center.forget C).IsEquivalence := by
  let := S.fusionCategory
  let F := S.property.ι ⋙ Center.forget C
  let : F.Full := fullOn_iff.mp ((transversal_iff_fullOn k S.isTensor).mp tr)
  exact FusionImage.isEquivalence_of_globalFPDim k F (Functor.FullyFaithful.ofFullyFaithful F) d

theorem braidingSection (S : Sub) (tr : Transversal k S.property (A))
    (d : S.fpDim = fusionGlobalFPDim (C := C) k) : IsBraidingSection S.property where
  lift X := by
    let := forget_equivalence k S tr d
    let F := S.property.ι ⋙ Center.forget C
    let Y := F.objPreimage X
    let e := F.objObjPreimageIso X
    exact ⟨transportHalfBraiding Y.obj.2 e,
      S.isTensor.of_iso (transportCenterIso Y.obj e) Y.property⟩
  full := fun {_ _} x y => (transversal_iff_fullOn k S.isTensor).mp tr _ _ x y
  tensor := S.isTensor.tensor

/-- The central section of a braiding has the required dimension and is transverse. -/
def imageSubcategory (b : BraidedCategory C) : TransverseSubcategory k C := by
  letI := b
  let : (Center.ofBraided C).Additive := ⟨by intros; exact Center.ext _ _ rfl⟩
  let : (Center.ofBraided C).Linear k := ⟨by intros; exact Center.ext _ _ rfl⟩
  let S := FusionImage.classes k (Center.ofBraided C) centerOfBraidedFullyFaithful
  refine ⟨S,(transversal_iff_fullOn k S.isTensor).mpr ?_,FusionImage.fpDim k _ _⟩
  intro X Y x y
  exact fullOn_braidingImage b X Y ((FusionImage.property k _ _ _).mp x)
    ((FusionImage.property k _ _ _).mp y)

theorem imageSubcategory_property (b : BraidedCategory C) :
    (imageSubcategory k b).val.property = braidingImage b := by
  let := b
  let : (Center.ofBraided C).Additive := ⟨by intros; exact Center.ext _ _ rfl⟩
  let : (Center.ofBraided C).Linear k := ⟨by intros; exact Center.ext _ _ rfl⟩
  ext Z
  exact FusionImage.property k (Center.ofBraided C) centerOfBraidedFullyFaithful Z

/-- Nikshych, Theorem 3.2. The source consists of braiding structures on
the given monoidal category, without quotienting by autoequivalences. -/
def braidingEquiv : BraidedCategory C ≃ TransverseSubcategory k C where
  toFun := imageSubcategory k
  invFun S := (braidingSection k S.val S.property.1 S.property.2).braiding
  left_inv b := by
    apply braidingImage_injective
    rw [IsBraidingSection.image_eq _ (fun e => (imageSubcategory k b).val.isTensor.of_iso e),
      imageSubcategory_property]
  right_inv S := by
    apply Subtype.ext
    have e := (imageSubcategory_property k
      (braidingSection k S.val S.property.1 S.property.2).braiding).trans
        (IsBraidingSection.image_eq _ (fun e => S.val.isTensor.of_iso e))
    exact le_antisymm ((ClosedSimpleClasses.property_le_iff _ _).mp e.le)
      ((ClosedSimpleClasses.property_le_iff _ _).mp e.ge)

end CatLib.FusionCenter
