/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-18 10:56:50 +08:00
-/
module
public import CatLib.TensorCategory.FPdimValues

public import CatLib.TensorCategory.ExactSequence.Embedding
public import CatLib.TensorCategory.ExactSequence.UnitPairing
public import CatLib.TensorCategory.ExactSequence.Central.Trivializing
public import CatLib.TensorCategory.Center.InductionWeight
public import CatLib.TensorCategory.Module.MinimalCoverDimension
public import CatLib.TensorCategory.DeligneDimension

/-! # Measuring the part of the induced algebra in the proposed kernel -/

@[expose] public section
noncomputable section
namespace CatLib
open CategoryTheory Limits MonoidalCategory Category
open FiniteTensorCategory
attribute [local instance] Abelian.hasFiniteBiproducts
set_option backward.isDefEq.respectTransparency false

variable (k : Type*) [Field k] [IsAlgClosed k] {B C D : Type*}
    [Category* B] [Category* C] [Category* D] [FiniteTensorCategory k B]
    [FiniteTensorCategory k C] [FiniteTensorCategory k D]
    {i : B ⥤ C} {F : C ⥤ D} [i.Additive] [i.Monoidal] [IsTensorFunctor k i]
    [F.Additive] [F.Monoidal] [IsTensorFunctor k F]

theorem IsSumOfTensorUnits.finrank {X : C} (h : IsSumOfTensorUnits X) :
    (Module.finrank k (X ⟶ 𝟙_ C) : ℝ) = fpDim k X := by
  obtain ⟨n,⟨e⟩⟩ := h
  rw [(Linear.homCongr k e (Iso.refl (𝟙_ C))).finrank_eq,
    (biproductHomLinearEquiv k _ _).finrank_eq,fpDim_iso k e,fpDim_biproduct k,Module.finrank_pi_fintype]
  simp [(scalar (C := C) k).finrank_eq]

namespace TensorFunctor

variable {G : C ⥤ B} {R : D ⥤ C} (b : i ⊣ G) (a : F ⊣ R)

include a in
theorem multiplicity {X : C} (t : tensorKernel F X) :
    (Module.finrank k (X ⟶ R.obj (𝟙_ D)) : ℝ) = fpDim k X := by
  rw [(LinearAdjunction.homEquiv k a X _).finrank_eq,IsSumOfTensorUnits.finrank k t,
    (IsTensorFunctor.toQuasiTensorStructure k F).finiteFPDim_map k]

include b a in
/-- Test against projective covers in B. The multiplicities of the part
of R(1) seen by B are the dimensions of those covers. -/
theorem kernel_weight (t : ∀ Y, tensorKernel F (i.obj Y)) :
    fpDim k (i.obj (G.obj (R.obj (𝟙_ D)))) = globalFPDim k B := by
  let := FiniteAbelianCategory.finite_simples (k := k) (C := B)
  let := Fintype.ofFinite (SimpleClass B)
  let P := SimpleProjectiveCovers.choose k B
  let q := IsTensorFunctor.toQuasiTensorStructure k i
  rw [q.finiteFPDim_map k,P.fpDim_sum_hom k,globalFPDim_eq_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [(LinearAdjunction.homEquiv k b (P.obj j) _).finrank_eq,
    multiplicity k a (t (P.obj j)),q.finiteFPDim_map k,mul_comm]

include a in
theorem index (d : DominantBySubobjects F) :
    fpDim k (R.obj (𝟙_ D)) = globalFPDim k C / globalFPDim k D := by
  let q := IsTensorFunctor.toQuasiTensorStructure k F
  rw [q.rightAdjointDimension k d.dominant a,fpDim_unit,mul_one]

variable [i.Full]

include a in
theorem exact_iff_mem (d : DominantBySubobjects F) (t : ∀ Y, tensorKernel F (i.obj Y)) :
    TensorExactSequence i F ↔ i.essImage (R.obj (𝟙_ D)) := by
  have iff := IsNormalTensorFunctor.iff_right k (leftFromRight a).2 a
  refine ⟨fun s => (s.kernel _).mpr (iff.mp s.normal),fun h => ?_⟩
  have le : i.essImage ≤ tensorKernel F := by
    rintro X ⟨Y,⟨e⟩⟩
    exact IsSumOfTensorUnits.iso (t Y) (F.mapIso e)
  exact ⟨iff.mpr (le _ h),d,inferInstance,inferInstance,
    fun X => ⟨le X,kernel_le k a _ (image_subcategory k i) h X⟩⟩

end TensorFunctor

open TensorFunctor

theorem FiniteTensorCategory.fpDim_le_of_mono {X Y : C} (f : X ⟶ Y) [Mono f] :
    fpDim k X ≤ fpDim k Y := by
  have seq : (ShortComplex.mk _ _ (cokernel.condition f)).ShortExact :=
    { exact := ShortComplex.exact_cokernel _ }
  have h := fpDim_shortExact k _ seq
  change fpDim k Y = fpDim k X + fpDim k (cokernel f) at h
  rw [h]
  apply le_add_of_nonneg_right
  by_cases z : IsZero (cokernel f)
  · exact ((fpDim_eq_zero_iff k _).mpr z).ge
  exact (fpDim_of_nonzero k z).le

/-- Proposition 3.10 for finite tensor categories. The gap is the dimension
of the cokernel of the maximal subobject of R(1) coming from B, times dim D. -/
theorem tensorSequence_dimension [i.Full] (d : DominantBySubobjects F)
    (t : ∀ Y, tensorKernel F (i.obj Y)) :
    globalFPDim k B * globalFPDim k D ≤ globalFPDim k C ∧
    (TensorExactSequence i F ↔ globalFPDim k C = globalFPDim k B * globalFPDim k D) := by
  let := colimits k (F := i)
  let := colimits k (F := F)
  let := FiniteRightAdjoint.isLeftAdjoint k i
  let := FiniteRightAdjoint.isLeftAdjoint k F
  let b := Adjunction.ofIsLeftAdjoint i
  let a := Adjunction.ofIsLeftAdjoint F
  let X := F.rightAdjoint.obj (𝟙_ D)
  let u := b.counit.app X
  have m : Mono u := mono_counit k b X
  have pos := QuasiTensorStructure.global_dimension_pos (D := D) k
  rw [← le_div_iff₀ pos,← div_eq_iff pos.ne',← index k a d,← kernel_weight k b a t,
    exact_iff_mem k a d t,← counit_iso_iff k b]
  exact ⟨fpDim_le_of_mono k u,fun _ => fpDim_iso k (asIso u).symm,
    fun h => isIso_of_mono_of_fpDim_eq k u h.symm⟩

theorem TensorExactSequence.dimension (s : TensorExactSequence i F) :
    globalFPDim k C = globalFPDim k B * globalFPDim k D := by
  let := s.full
  exact (tensorSequence_dimension k s.dominant s.trivial).2.mp s

theorem TensorExactSequence.adjoint_dimension (s : TensorExactSequence i F)
    {R : D ⥤ C} (a : F ⊣ R) (Y : D) :
    fpDim k (R.obj Y) = globalFPDim k B * fpDim k Y := by
  have pos := QuasiTensorStructure.global_dimension_pos (D := D) k
  rw [(IsTensorFunctor.toQuasiTensorStructure k F).rightAdjointDimension k s.dominant.dominant a,
    s.dimension k,mul_div_cancel_right₀ _ pos.ne']

end CatLib
