/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-18 00:10:07 +08:00
-/
module

public import CatLib.FusionCategory.Center.BraidingData

/-! # Braidings on a nondegenerate braided fusion category -/

@[expose] public section
noncomputable section
namespace CatLib.FusionCenter
open CategoryTheory MonoidalCategory Limits TensorIdentityAut
open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000
attribute [local instance] centerRigid Abelian.hasFiniteBiproducts
variable (k : Type*) [Field k] [IsAlgClosed k] [CharZero k] {C : Type*} [Category* C]
  [BraidedFusionCategory k C] [Fintype (SimpleClass C)]
local notation "ZC" => Center C
local notation "Alg" => centralInductionObj k (𝟙_ C)
attribute [local instance] FusionCategory.center
variable [Fintype (SimpleClass (Center C))]
local notation "Sub" => ClosedSimpleClasses k (Center C)
open Nondegenerate
local notation "FR" => fusionBasedRingData (C := C) k
local notation "I" => SimpleClass C
local notation "u" => fusionUnitClass (C := C) k
variable (nd : IsMugerNondegenerate C)
local notation "L" => centerPairs k nd
variable {G : Type*} [Group G]
  (d f : Subgrading (fusionBasedRingData (C := C) k) G)

theorem braidingData_congr {H : Type*} [Group H] (d' f' : Subgrading (FR) H)
    (h : d.SameData f d' f') (nd : IsMugerNondegenerate C) :
    BraidingData k d f ↔ BraidingData k d' f' := by
  rw [braidingData_iff k nd,braidingData_iff k nd,((centerPairs k nd).goursat_unique d f d' f').mpr h]

theorem support_valid (S : Sub) :
    (Transversal k S.property (Alg) ∧ S.fpDim = fusionGlobalFPDim (C := C) k) ↔
       BraidingData k ((L).support S).fst ((L).support S).snd := by
  rw [braidingData_iff k nd, (L).goursat]

/-- Nikshych, Theorem 4.1. The support of pairs represents a pair of
faithful gradings modulo simultaneous relabelling, by Goursat uniqueness. -/
def nondegenerateBraidingEquiv (nd : IsMugerNondegenerate C) : BraidedCategory C ≃
    {P : PairSupport (FR) (FR) // BraidingData k P.fst P.snd} :=
  (braidingEquiv k).trans (Equiv.subtypeEquiv (centerPairs k nd).supportEquiv (support_valid k nd))

def pairCrossing (X Y V : C) : (X ⊗ Y) ⊗ V ≅ V ⊗ (X ⊗ Y) :=
  α_ _ _ _ ≪≫ whiskerLeftIso X (β_ V Y).symm ≪≫ (α_ _ _ _).symm ≪≫
    whiskerRightIso (β_ X V) Y ≪≫ α_ _ _ _

/-- On a matched pair the new braiding crosses the second factor
backwards and the first factor forwards, using the original braiding. -/
theorem matched_braiding (b : BraidedCategory C) (i j : I)
    (h : (nondegenerateBraidingEquiv k nd b).val.rel i j) (V : C) :
    b.braiding (i.rep ⊗ j.rep) V = pairCrossing k i.rep j.rep V := by
  let : BraidedCategory C := BraidedFusionCategory.instBraided (k := k)
  let W := (Center.ofBraided C).obj i.rep ⊗ (reverseBraided (A := C)).obj j.rep
  let U := (imageSubcategory k b).val
  have w : (imageSubcategory k b).val.property W :=
    U.isTensor.of_iso (braidedPairLabelRepIso (K := k) nd i j)
      ((U.simple_rep ((L).equiv (i,j))).mpr h)
  rw [imageSubcategory_property] at w
  exact ((braidingImage_iff b W).mp w V).symm

end CatLib.FusionCenter
