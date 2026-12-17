/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-11 02:10:02 +08:00
-/
module

public import CatLib.FusionCategory.Center.RestrictionIndex
public import CatLib.FusionCategory.Center.Fusion
public import CatLib.FusionCategory.EssentialImage
public import CatLib.FusionCategory.Dimension.RegularObject
public import CatLib.FusionRing.Dimension.FPDimIntegrality

/-! # Lagrange's theorem for fusion subcategories

For a fusion subcategory `D ⊆ C`, the index `FPdim(C) / FPdim(D)` is the
regular Hom weight of the relative unit under restriction from `Z(C)`.
Thus it is a nonnegative integral combination of FP dimensions of objects.

See Etingof, Nikshych and Ostrik, *On fusion categories*, Proposition 8.15.
-/

@[expose] public section
noncomputable section
namespace CatLib
open CategoryTheory MonoidalCategory
open scoped Classical
set_option backward.isDefEq.respectTransparency false

variable (k : Type*) [Field k] [IsAlgClosed k] {C : Type*} [Category* C] [FusionCategory k C]

/-- Every object has algebraic integer dimension `FPdim(X)`. -/
theorem fusionFPDim_isIntegral (X : C) : IsIntegral ℤ (fusionFPDim k X) := by
  let := FiniteAbelianCategory.finite_simples (k := k) (C := C)
  let := Fintype.ofFinite (SimpleClass C)
  rw [fusionFPDim_eq_basedRing]
  let B := fusionBasedRingData (C := C) k
  have u := (fusionBasedRingData_isFusion (C := C) k).2
  exact B.toPositiveBasis.fpDim_integral u (B.isTransitive_of_unital u) _

/-- The sum `∑ᵢ FPdim(Xᵢ) * dim Hom(F(Xᵢ),Y)` is an algebraic integer. -/
theorem regularHomWeight_isIntegral [Fintype (SimpleClass C)]
    {B : Type*} [Category* B] [Preadditive B] [Linear k B] (F : C ⥤ B) (Y : B) :
    IsIntegral ℤ (regularHomWeight k F Y) := by
  exact IsIntegral.sum _ fun i _ =>
    (fusionFPDim_isIntegral k i.rep).mul (isIntegral_natCast _)

namespace ClosedSimpleClasses
attribute [local instance] FusionCenter.centerRigid
variable {k} [Fintype (SimpleClass C)] (S : ClosedSimpleClasses k C)

/-- The categorical index `[C : S]` uses the intrinsic FP dimension of `S`. -/
def fpIndex : ℝ := fusionGlobalFPDim (C := C) k / S.fpDim

/-- The unit of `S` contributes one to its dimension. -/
theorem one_le_fpDim : 1 ≤ S.fpDim := by
  let := S.fusionCategory
  exact one_le_fusionGlobalFPDim k S.Category

/-- The index is the weight of the relative unit for `Z(C) → Z_S(C)`. -/
theorem fpIndex_eq_restrictionWeight
    [IsFusionCategory k (Center C)] [Fintype (SimpleClass (Center C))] :
    letI := FusionCategory.ofExisting k (Center C)
    S.fpIndex = regularHomWeight k (RelativeCenter.restrict S.property.ι)
      (𝟙_ (RelativeCenter S.property.ι)) := by
  let := FusionCategory.ofExisting k (Center C)
  apply (div_eq_iff (lt_of_lt_of_le zero_lt_one S.one_le_fpDim).ne').mpr
  rw [mul_comm]
  exact (FusionCenter.fpDim_mul_restrictionWeight S).symm

/-- Categorical Lagrange theorem for a full fusion subcategory `S ⊆ C`. -/
theorem fpIndex_isIntegral [CharZero k] : IsIntegral ℤ S.fpIndex := by
  let := FusionCategory.center k C
  let := FiniteAbelianCategory.finite_simples (k := k) (C := Center C)
  let := Fintype.ofFinite (SimpleClass (Center C))
  rw [S.fpIndex_eq_restrictionWeight]
  exact regularHomWeight_isIntegral k _ _

/-- The only subcategory of index one is the whole category. -/
theorem fpIndex_eq_one_iff : S.fpIndex = 1 ↔ S = ⊤ := by
  rw [fpIndex, div_eq_iff (lt_of_lt_of_le zero_lt_one S.one_le_fpDim).ne', one_mul,
    ← fpDim_top]
  refine ⟨fun e => ?_, fun e => by rw [e]⟩
  by_contra h
  exact (strictMono_fpDim (lt_top_iff_ne_top.mpr h)).ne e.symm

variable [CharZero k]

/-- A central object realizing the index, with one copy of `Zᵢ` per
independent intertwiner from its restriction to the relative unit. -/
def indexObject : Center C := by
  letI := FusionCategory.center k C
  letI := FiniteAbelianCategory.finite_simples (k := k) (C := Center C)
  letI := Fintype.ofFinite (SimpleClass (Center C))
  exact regularHomObject k (RelativeCenter.restrict S.property.ι) (𝟙_ _)

/-- Forgetting the crossing of the index object realizes `[C : S]` in `C`. -/
theorem fpDim_indexObject : fusionFPDim k S.indexObject.1 = S.fpIndex := by
  let := FusionCategory.center k C
  let := FiniteAbelianCategory.finite_simples (k := k) (C := Center C)
  let := Fintype.ofFinite (SimpleClass (Center C))
  rw [S.fpIndex_eq_restrictionWeight, FusionCenter.fpDim_center_underlying]
  exact fpDim_regularHomObject k _ _

/-- A proper fusion subcategory has index at least two. The regular Hom
object contains the unit because restriction is a tensor functor. -/
theorem two_le_fpIndex (proper : S ≠ ⊤) : 2 ≤ S.fpIndex := by
  let := FusionCategory.center k C
  let := FiniteAbelianCategory.finite_simples (k := k) (C := Center C)
  let := Fintype.ofFinite (SimpleClass (Center C))
  have ne := mt S.fpIndex_eq_one_iff.mp proper
  rw [S.fpIndex_eq_restrictionWeight] at ne ⊢
  let F := RelativeCenter.restrict S.property.ι
  let Y := 𝟙_ (RelativeCenter S.property.ι)
  let f := (Functor.Monoidal.εIso F).inv
  have nz : f ≠ 0 := by
    intro h
    let : Simple (𝟙_ C) := FusionCategory.simpleUnit k
    have e := congrArg (RelativeCenter.forget S.property.ι).map h
    apply id_nonzero (𝟙_ C)
    exact e.trans ((RelativeCenter.forget S.property.ι).map_zero _ _)
  exact (regularHomWeight_gap k F Y f nz).resolve_left ne

end ClosedSimpleClasses

/-- Lagrange for any fully faithful linear tensor functor `F : C ⥤ D`,
without identifying the source with a literal subcategory. -/
theorem categoricalLagrange [CharZero k] {D : Type*} [Category* D] [FusionCategory k D]
    (F : C ⥤ D) [F.Additive] [F.Linear k] [F.Monoidal] (ff : F.FullyFaithful) :
    IsIntegral ℤ (fusionGlobalFPDim (C := D) k / fusionGlobalFPDim (C := C) k) := by
  let := FiniteAbelianCategory.finite_simples (k := k) (C := C)
  let := Fintype.ofFinite (SimpleClass C)
  let := FiniteAbelianCategory.finite_simples (k := k) (C := D)
  let := Fintype.ofFinite (SimpleClass D)
  rw [← FusionImage.fpDim k F ff]
  exact (FusionImage.classes k F ff).fpIndex_isIntegral

end CatLib
