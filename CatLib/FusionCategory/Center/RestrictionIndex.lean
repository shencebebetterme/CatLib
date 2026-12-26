/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-09 20:43:22 +08:00
-/
module

public import CatLib.FusionCategory.Center.RelativeInductionWeight
public import CatLib.LinearAlgebra.BoundedHarmonic

/-! # The index of restriction to the relative center

The weighted sum of intertwiners from the restricted central simples to the
relative unit is the quotient of the ambient and subcategory FP dimensions.
The proof splits relative induction off absolute induction. Its underlying
object at the unit is supported, so it crosses its complement in the relative
center. Boundedness of the normalized Hom weight then determines its value.
-/

@[expose] public section
noncomputable section
open CategoryTheory MonoidalCategory Limits
open scoped Classical
namespace CatLib.FusionCenter
set_option backward.isDefEq.respectTransparency false
attribute [local instance] centerRigid Abelian.hasFiniteBiproducts
variable {k : Type*} [Field k] [IsAlgClosed k] {C : Type*} [Category* C] [FusionCategory k C]
  [Fintype (SimpleClass C)] (S : ClosedSimpleClasses k C)
local notation "R" => RelativeCenter S.property.ι

/-- Relative induction of a supported object remains supported. -/
theorem relativeInduction_supported {V : C} (hV : S.property V) : S.property (relativeInductionObj k S V).1 := by
  let W (i : {i // S.mem i}) := (i.val.rep ⊗ V) ⊗ i.val.repᘁ
  have h (i : {i // S.mem i}) : S.property (W i) := by
    have s := (S.simple_rep _).mpr i.property
    have h₁ : S.property (i.val.rep ⊗ V) := ObjectProperty.prop_tensor s hV
    exact ObjectProperty.prop_tensor h₁ (S.rightDual_mem s)
  change S.property (⨁ W)
  intro j ⟨f,hf⟩
  by_contra hj
  apply hf
  apply biproduct.hom_ext
  intro l
  rw [zero_comp]
  by_contra nz
  exact hj (h l j ⟨_,nz⟩)

variable [IsFusionCategory k (Center C)] [Fintype (SimpleClass (Center C))]
local instance : FusionCategory k (Center C) := FusionCategory.ofExisting k (Center C)

/-- The FP dimension of a subcategory times the weighted unit multiplicity
of restriction from the Drinfeld center is the ambient FP dimension. -/
theorem fpDim_mul_restrictionWeight :
    S.fpDim * regularHomWeight k (RelativeCenter.restrict S.property.ι) (𝟙_ R) =
      fusionGlobalFPDim (C := C) k := by
  let F := RelativeCenter.restrict S.property.ι
  let H := RelativeCenter.forget S.property.ι
  let A := centralInductionObj k (𝟙_ C)
  let J := relativeInductionObj k S (𝟙_ C)
  let w := regularHomWeight k F
  let d (Y : R) := fusionFPDim k Y.1
  have jdim : d J = S.fpDim := by
    change fusionFPDim k (relativeInductionObj k S (𝟙_ C)).1 = _
    rw [fpDim_relativeInductionObj, fusionFPDim_unit, mul_one]
  have pos : 0 < d J := by
    rw [jdim, S.fpDim_eq_sum]
    exact Finset.sum_pos' (fun _ _ => sq_nonneg _) ⟨fusionUnitClass k,
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, S.unit⟩, sq_pos_of_pos (fusionFPDim_rep_pos k _)⟩
  obtain ⟨G,b,hb,ht⟩ := exists_complementary_bicone (relativeInductionRetract k S (𝟙_ C))
  have dims : d (F.obj A) = d J + d G := by
    have z := fusionFPDim_bicone k (H.mapBinaryBicone b) (mapBicone_total b ht H)
    change d b.pt = _ at z
    exact hb ▸ z
  have isoW {X Y : R} (e : X ≅ Y) : w X = w Y := regularHomWeight_iso k F e
  let := RelativeCenter.restrictPairing S.property.ι A (Aᘁ : Center C)
  have sum (Y : R) : w (J ⊗ Y) + w (G ⊗ Y) = (d J + d G) * w Y := by
    let T := tensorRight Y
    have z := (regularHomWeight_bicone k F (T.mapBinaryBicone b) (mapBicone_total b ht T)).symm
    change w (J ⊗ Y) + w (G ⊗ Y) = w (b.pt ⊗ Y) at z
    rw [hb] at z
    have h : w (F.obj A ⊗ Y) = fusionFPDim k A * w Y := regularHomWeight_tensor k F A Y
    have da : d (F.obj A) = fusionFPDim k A := fpDim_center_underlying A
    exact z.trans (h.trans (by rw [← da, dims]))
  have twist : J ⊗ G ≅ G ⊗ J :=
    (RelativeCenter.crossingSupported G J (relativeInduction_supported S (ObjectProperty.prop_unit _))).symm
  have commute (Y : R) : w (J ⊗ (G ⊗ Y)) = w (G ⊗ (J ⊗ Y)) :=
    isoW ((α_ J G Y).symm ≪≫ whiskerRightIso twist Y ≪≫ α_ G J Y)
  have scale := weight_of_commuting_summands (fun Y : R => J ⊗ Y) (fun Y : R => G ⊗ Y) w d
    pos (show 0 ≤ d G from (TensorCategory.FrobeniusPerron.FPdim_nonneg _))
    (fun Y => Finset.sum_nonneg fun i _ => mul_nonneg (fusionFPDim_rep_pos k i).le (Nat.cast_nonneg _))
    (fun _ => (TensorCategory.FrobeniusPerron.FPdim_nonneg _)) (regularHomWeight_restrict_le S)
    (fun Y => fusionFPDim_tensor k J.1 Y.1) (fun Y => fusionFPDim_tensor k G.1 Y.1)
    sum commute (𝟙_ R)
  rw [isoW (ρ_ J), jdim] at scale
  rw [← scale]
  simpa only [fusionFPDim_unit, mul_one] using regularHomWeight_relativeInduction S (𝟙_ C)

end CatLib.FusionCenter
