/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-18 11:02:09 +08:00
-/
module
public import CatLib.TensorCategory.FPdimValues

public import CatLib.TensorCategory.ExactSequence.KernelDimension

/-! # Normality at index two -/

@[expose] public section
noncomputable section
namespace CatLib
open CategoryTheory Limits MonoidalCategory Category
open FiniteTensorCategory
attribute [local instance] Abelian.hasFiniteBiproducts
set_option backward.isDefEq.respectTransparency false


namespace TensorFunctor

variable (k : Type*) [Field k] [IsAlgClosed k] {C D : Type*}
    [Category* C] [Category* D] [FusionCategory k C] [FiniteTensorCategory k D]
    {F : C ⥤ D} [F.Additive] [F.Monoidal] [IsTensorFunctor k F]
    {R : D ⥤ C} (a : F ⊣ R)

include a in
/-- The complement of the unit in the induced algebra has dimension one.
Its inclusion transposes to an isomorphism onto the target unit. -/
theorem index_two_decomposition (dim : fpDim k (R.obj (𝟙_ D)) = 2) :
    ∃ J : C, Nonempty (R.obj (𝟙_ D) ≅ (𝟙_ C) ⊞ J) ∧ Nonempty (F.obj J ≅ 𝟙_ D) := by
  let : Simple (𝟙_ C) := RingCategory.simpleUnit k
  let : Simple (𝟙_ D) := RingCategory.simpleUnit k
  let E := LinearAdjunction.homEquiv k a (𝟙_ C) (𝟙_ D)
  let u := E.symm (Functor.Monoidal.εIso F).inv
  have nu : u ≠ 0 := by
    intro h
    have w := congrArg E h
    rw [map_zero] at w
    have z := (E.apply_symm_apply _).symm.trans w
    exact Simple.not_isZero (𝟙_ D) (IsZero.of_epi_eq_zero _ z)
  let := mono_of_nonzero_from_simple nu
  let J := cokernel u
  let S := ShortComplex.mk _ _ (cokernel.condition u)
  have ex : S.ShortExact := { exact := ShortComplex.exact_cokernel _ }
  have dj := fpDim_shortExact k S ex
  change fpDim k (R.obj (𝟙_ D)) = fpDim k (𝟙_ C) + fpDim k J at dj
  rw [dim,fpDim_unit] at dj
  have d : fpDim k J = 1 := by linarith
  let : Projective S.X₃ := projective_of_semisimple (IsMultifusionCategory.semisimple (k := k)) _
  let r := ex.splittingOfProjective
  let p := LinearAdjunction.homEquiv k a J (𝟙_ D)
  have nz : p r.s ≠ 0 := by
    intro z
    have v := p.injective (z.trans p.map_zero.symm)
    have t : 𝟙 J = 0 := r.s_g.symm.trans (by rw [v,zero_comp])
    exact one_ne_zero (d.symm.trans ((fpDim_eq_zero_iff k J).mpr ((IsZero.iff_id_eq_zero _).mpr t)))
  let := epi_of_nonzero_to_simple nz
  let := isIso_of_epi_of_fpDim_eq k (p r.s) (by
    rw [(IsTensorFunctor.toQuasiTensorStructure k F).finiteFPDim_map k,d,fpDim_unit])
  exact ⟨J,⟨r.isoBinaryBiproduct⟩,⟨asIso (p r.s)⟩⟩

theorem normal_of_index_two (d : DominantBySubobjects F)
    (dim : globalFPDim k C / globalFPDim k D = 2) : IsNormalTensorFunctor F := by
  let := colimits k (F := F)
  let := FiniteRightAdjoint.isLeftAdjoint k F
  let b := Adjunction.ofIsLeftAdjoint F
  obtain ⟨J,⟨e⟩,⟨j⟩⟩ := index_two_decomposition k b ((index k b d).trans dim)
  apply (IsNormalTensorFunctor.iff_right k (leftFromRight b).2 b).mpr
  let P := tensorKernel F
  have := (kernel k F).closedUnderSubobjects
  have := (kernel k F).closedUnderFiniteProducts
  apply P.prop_of_mono (e ≪≫ biprod.isoProd _ _).hom
  exact P.prop_prod _ _ (kernel k F).unit (IsSumOfTensorUnits.unit.iso j.symm)

theorem index_two (d : DominantBySubobjects F)
    (dim : globalFPDim k C / globalFPDim k D = 2) :
    TensorExactSequence (tensorKernel F).ι F ∧
    (letI := (kernel k F).isMonoidal
     letI := (kernel k F).finiteTensorCategory k
     globalFPDim k (tensorKernel F).FullSubcategory = 2) := by
  have h := normal_of_index_two k d dim
  let := colimits k (F := F)
  let := FiniteRightAdjoint.isLeftAdjoint k F
  let b := Adjunction.ofIsLeftAdjoint F
  exact ⟨.of_kernel h d,(kernel_dimension k b h).trans ((index k b d).trans dim)⟩

end TensorFunctor
end CatLib
