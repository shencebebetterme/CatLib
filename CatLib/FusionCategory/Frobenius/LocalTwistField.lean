/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-18 22:50:24 +08:00
-/
module

public import CatLib.FusionCategory.Frobenius.FourTwistCubic
public import CatLib.FusionCategory.Center.WindingOne
public import CatLib.FusionCategory.Center.PositiveCharacter
public import CatLib.FusionCategory.Center.CharacterLabel
public import CatLib.FusionCategory.Grading.DimensionFields
public import CatLib.FusionCategory.Dimension.MoritaIntegrality
public import CatLib.NumberTheory.RealCyclotomicIntersection

/-! # Character fields from twists over a single simple

A one-dimensional character is a normalized Hopf row at a twist-one
constituent of the induced unit. If all twists over a simple have a
common n-th power, its character value times a phase is a trace of
period n. This needs no positivity assumption on the pivot.
-/

@[expose] public section
noncomputable section
namespace CatLib.Frobenius.Tower
open CategoryTheory MonoidalCategory FusionCenter CharacterProjector IntermediateField
open scoped Classical ComplexConjugate
attribute [local instance] centerRigid
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000
set_option synthInstance.maxSize 4096

variable {C : Type*} [Category* C] [FusionCategory ℂ C] [Fintype (SimpleClass C)]
    [IsFusionCategory ℂ (Center C)] [Fintype (SimpleClass (Center C))]
    (p : PivotalStructure C) (hs : p.IsSpherical)
local notation "J" => SimpleClass (Center C)
local notation "B" => restrictionCoeff ℂ (Center.forget C)

theorem character_mass (i : SimpleClass C) (χ : GrothendieckRing C →+* ℂ) :
    (∑ b : J, χ (GrothendieckRing.of b.rep.1) / dualCodegree χ * (B i b : ℂ)) =
      χ (GrothendieckRing.of i.rep) := by
  let I := (inductionAdjunction (C := C) ℂ).1
  let ψ := χ.comp (ModularDimension.forgetRingHom (C := C))
  have val (Z : Center C) : ψ (GrothendieckRing.of Z) = χ (GrothendieckRing.of Z.1) := by
    simp [ψ]
  have mass := character_induction χ i.rep
  rw [show χ (GrothendieckRing.of (inductionEnd i.rep)) =
    ψ (GrothendieckRing.of (I.obj i.rep)) from (val (I.obj i.rep)).symm,
    GrothendieckRing.of_eq_sum_simples ℂ (I.obj i.rep)] at mass
  simp only [map_sum,zsmul_eq_mul,Int.cast_natCast,map_mul,map_natCast,val,I,
    adjoint_multiplicity ℂ (inductionAdjunction (C := C) ℂ).2] at mass
  have nz : dualCodegree χ ≠ 0 := fun z => (InducedUnit.dualCodegree_positive χ).ne' (congrArg Complex.re z)
  apply (mul_right_inj' nz).mp
  rw [Finset.mul_sum,← show _ = dualCodegree χ * χ (GrothendieckRing.of i.rep) from mass]
  refine Finset.sum_congr rfl fun b _ => ?_
  field_simp

theorem character_moment (i : SimpleClass C) (χ : GrothendieckRing C →+* ℂ) (m : ℕ) :
    ∃ b : J, twistScalar ℂ (ribbonCenterOfSpherical ℂ p hs) b = 1 ∧
      let T := generalizedRotationUnit p (ribbonCenterOfSpherical ℂ p hs)
        (centerBraidingTwist_induced p) b i.rep m
      T.val ^ (m+1) = 1 ∧ LinearMap.trace ℂ _ T.val =
        ∑ j : J, conj (χ (GrothendieckRing.of j.rep.1) / dualCodegree χ * (B i j : ℂ)) *
          twistScalar ℂ (ribbonCenterOfSpherical ℂ p hs) j ^ (m+1) := by
  let r := ribbonCenterOfSpherical ℂ p hs
  let ht := centerBraidingTwist_induced p
  let b := characterLabel p hs χ
  obtain ⟨tw,-,row⟩ := characterLabel_spec p hs χ
  change ∀ j, r.sMatrix ℂ b j / (∑ a : SimpleClass C, pivotalDimension ℂ p a.rep ^ 2) = _ at row
  let T := generalizedRotationUnit p r ht b i.rep m
  have period : T.val ^ (m+1) = 1 := by
    rw [generalizedRotationUnit_val,generalizedRotationLinear_pow_simple p r ht b i.rep m,
      show twistScalar ℂ r b = 1 from tw,inv_one,one_smul]
  refine ⟨b,tw,period,?_⟩
  change LinearMap.trace ℂ _ T.val = _
  rw [show LinearMap.trace ℂ _ T.val = generalizedIndicator p r ht b i.rep m 1 by
    rw [generalizedIndicator,zpow_one],centerWindingOneFormula p hs r ht]
  refine Finset.sum_congr rfl fun j _ => ?_
  have swap : Module.finrank ℂ (j.rep.1 ⟶ i.rep) = B i j :=
    (simple_hom_finrank_swap ℂ i.rep j.rep.1).symm
  dsimp only
  rw [Matrix.conjTranspose_apply,Complex.star_def,swap]
  change conj (r.sMatrix ℂ j b / (∑ a : SimpleClass C, pivotalDimension ℂ p a.rep ^ 2)) * _ = _
  rw [sMatrix_swap r j b,row,map_mul,map_natCast]
  ring

theorem local_character_field (i : SimpleClass C) (χ : GrothendieckRing C →+* ℂ)
    {n : ℕ} (pos : 0 < n) {u : ℂ} (common : ∀ z ∈ spectrum p hs i, z ^ n = u) :
    u * conj (χ (GrothendieckRing.of i.rep)) ∈ indicatorValueField ℂ n := by
  cases n with
  | zero => omega
  | succ m =>
    obtain ⟨b,_,period,eq⟩ := character_moment p hs i χ m
    have mem := finiteOrderTrace_mem_indicatorValueField _ _ period
    rw [eq] at mem
    rw [← character_mass i χ,map_sum,Finset.mul_sum]
    convert mem using 1
    refine Finset.sum_congr rfl fun j _ => ?_
    by_cases h : B i j = 0
    · simp [h]
    have pw : twistScalar ℂ (ribbonCenterOfSpherical ℂ p hs) j ^ (m+1) = u := common _
      (Finset.mem_image.mpr ⟨j,Finset.mem_filter.mpr ⟨Finset.mem_univ _,h⟩,rfl⟩)
    rw [pw]
    ring

theorem fpDim_mem_local_field (i : SimpleClass C) (gen : IsTensorGenerator i.rep)
    {n : ℕ} (pos : 0 < n) (roots : ∀ z ∈ spectrum p hs i, z ^ n = 1) (X : C) :
    (fusionFPDim ℂ X : ℂ) ∈ indicatorValueField ℂ n := by
  have h := local_character_field p hs i (Complex.ofRealHom.comp (fusionFPCharacter ℂ)) pos roots
  change 1 * conj ((fusionFPCharacter ℂ (GrothendieckRing.of i.rep) : ℝ) : ℂ) ∈ _ at h
  rw [one_mul,Complex.conj_ofReal,fusionFPCharacter_of] at h
  exact (adjoin_simple_le_iff.mpr h) (gen.fpDim_mem ℂ X)

theorem integral_of_local_quadratic (i : SimpleClass C) (gen : IsTensorGenerator i.rep)
    {n : ℕ} (lo : 2 < n) (two : n.totient = 2) (roots : ∀ z ∈ spectrum p hs i, z ^ n = 1) :
    IsIntegralFusion (C := C) ℂ := by
  let H := ℚ⟮(fusionFPDim ℂ i.rep : ℂ)⟯
  have real : H ≤ (IsScalarTower.toAlgHom ℚ ℝ ℂ).fieldRange :=
    adjoin_simple_le_iff.mpr ⟨fusionFPDim ℂ i.rep,rfl⟩
  have dv := twice_real_degree_dvd_totient H lo
    (adjoin_simple_le_iff.mpr (fpDim_mem_local_field p hs i gen (by omega) roots i.rep)) (fun z hz => by
      obtain ⟨a,rfl⟩ := real hz
      exact Complex.conj_ofReal a)
  rw [two] at dv
  have bot : H = ⊥ := finrank_eq_one_iff.mp
    (Nat.dvd_one.mp (Nat.dvd_of_mul_dvd_mul_left (by decide : 0 < 2) (by simpa using dv)))
  intro X
  have hx : (fusionFPDim ℂ X : ℂ) ∈ H := gen.fpDim_mem ℂ X
  rw [bot] at hx
  obtain ⟨q,hq⟩ := mem_bot.mp hx
  exact integral_fpDim_of_rat ℂ q (Complex.ofReal_injective (by rw [Complex.ofReal_ratCast]; exact hq.symm))

end CatLib.Frobenius.Tower
