/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-07 20:09:09 +08:00
-/
module

public import CatLib.FusionCategory.Sphericalization.Descent
public import CatLib.FusionCategory.Sphericalization.Dimension
public import CatLib.FusionCategory.Indicators.IndicatorSpherical

/-! # The signed and positive dimension characters of a spherical cover -/

@[expose] public section
noncomputable section
namespace CatLib.SelfDualSphericalization

open CategoryTheory CategoryTheory.MonoidalCategory CatLib FusionCenter
set_option backward.isDefEq.respectTransparency false

variable {C : Type*} [Category* C] [Abelian C] [Linear ℂ C] [MonoidalCategory C]
    [RigidCategory C] [MonoidalPreadditive C] [IsFusionCategory ℂ C]
    [Fintype (SimpleClass C)] (sd : SelfDualSimples C)

attribute [local instance] monoidal abelian coverRigid coverMonoidalPreadditive coverFusion

/-- The two real dimension characters of a self-dual category and the
global-dimension quotient supplied by ENO integrality. -/
structure DimensionCharacters where
  signed : SimpleClass C → ℝ
  ordinary : SimpleClass C → ℝ
  positive (i) : 0 < ordinary i
  signed_eq (i) : (signed i : ℂ) = quantumDimension ℂ (lift sd i.rep).1.hom
  signed_ne_zero (i) : signed i ≠ 0
  signed_unit : signed (fusionUnitClass ℂ) = 1
  ordinary_unit : ordinary (fusionUnitClass ℂ) = 1
  signed_product (i j : SimpleClass C) : signed i * signed j =
    ∑ l, (signedCoefficient sd i j l : ℝ) * signed l
  ordinary_product (i j : SimpleClass C) : ordinary i * ordinary j =
    ∑ l, (fusionMultiplicity ℂ i.rep j.rep l.rep : ℝ) * ordinary l
  signed_integral (i) : IsIntegral ℤ (signed i : ℂ)
  global : fusionGlobalFPDim (C := C) ℂ = ∑ i, ordinary i^2
  quotient : IsIntegral ℤ (((∑ i, signed i^2) / (∑ i, ordinary i^2) : ℝ) : ℂ)

/-- The actual cover provides both dimension characters and all their relations. -/
def dimensionCharacters : DimensionCharacters sd := by
  classical
  let : Finite (SimpleClass (Cover sd)) := FiniteAbelianCategory.finite_simples (k := ℂ)
  let := Fintype.ofFinite (SimpleClass (Cover sd))
  let χ := (exists_positive_grothendieck_character (C := C)).choose
  have hχ := (exists_positive_grothendieck_character (C := C)).choose_spec
  let d (i : SimpleClass C) := χ (GrothendieckRing.of i.rep)
  let N (i j k : SimpleClass C) := fusionMultiplicity ℂ i.rep j.rep k.rep
  have ordinary (i j : SimpleClass C) : d i * d j = ∑ k, (N i j k : ℝ) * d k := by
    dsimp only [d,N]
    rw [← map_mul, ← GrothendieckRing.of_tensor, GrothendieckRing.of_eq_sum_simples ℂ]
    simp [fusionMultiplicity,zsmul_eq_mul]
  let t (i : SimpleClass C) := (lift sd i.rep).1
  let x (i : SimpleClass C) := quantumDimension ℂ (t i).hom
  let a (i : SimpleClass C) := (x i).re
  let s := signedCoefficient sd
  let p := coverPivotal sd
  have dim (i : SimpleClass C) : pivotalDimension ℂ p (positive sd i) = x i :=
    coverPivotal_dimension sd (positive sd i)
  have ca (i : SimpleClass C) : (a i : ℂ) = x i := by
    apply Complex.conj_eq_iff_re.mp
    rw [← dim]
    exact sphericalDimension_real p (coverPivotal_spherical sd) _
  have ints (i : SimpleClass C) : IsIntegral ℤ (a i : ℂ) := by
    rw [ca,← dim]
    exact pivotalDimension_isIntegral ℂ p _
  have mult (i j : SimpleClass C) : a i * a j = ∑ k, (s i j k : ℝ) * a k := by
    apply Complex.ofReal_injective
    simp only [Complex.ofReal_mul, Complex.ofReal_sum, Complex.ofReal_intCast, ca]
    simpa [s,signedCoefficient,x,t] using dimension_product sd i j
  have du : a (fusionUnitClass ℂ) = 1 := by
    apply Complex.ofReal_injective
    rw [ca, ← dim, Complex.ofReal_one]
    exact (congrArg (TensorCategory.unitEndEquiv (C := Cover sd) (k := ℂ)).symm
      (pivotalDimension_iso p (positiveUnitIso sd))).trans (pivotalDimension_unit p)
  have dsq : categoricalDimOfIso ℂ t = ∑ i, (a i : ℂ) ^ 2 := by
    have rep (i : SimpleClass C) : squaredNormOfIso ℂ (t i) = (a i : ℂ)^2 := by
      have h : t i = selfDualLift (sd i).some := Iso.ext (comparison_simple sd i.rep (sd i).some)
      rw [ca]
      change squaredNormOfIso ℂ (t i) = quantumDimension ℂ (t i).hom ^ 2
      rw [h,squaredNorm_selfDualLift]
    unfold categoricalDimOfIso
    simp only [rep]
    congr
    apply Subsingleton.elim
  have global := ModularDimension.globalFPDim_of_character χ hχ
  refine ⟨a,d,hχ,ca,?_,du,?_,mult,ordinary,ints,global,?_⟩
  · intro i h
    exact simple_quantumDimension_ne_zero ℂ (t i) ((ca i).symm.trans (by simp [h]))
  · simp [d, GrothendieckRing.of_iso (fusionUnitClassRepIso (C := C) ℂ),GrothendieckRing.of_unit]
  · rw [show (∑ i, (d i)^2) = _ from global.symm]
    simp only [Complex.ofReal_div,Complex.ofReal_sum,Complex.ofReal_pow,← dsq]
    exact dimension_quotient sd t

end CatLib.SelfDualSphericalization
