/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-07 20:07:54 +08:00
-/
module

public import CatLib.FusionCategory.Sphericalization.WeaklyIntegral
public import CatLib.FusionCategory.Dimension.GaloisDimension
public import CatLib.FusionCategory.Sphericalization.CodegreeQuotient

/-! # Perron bounds for the signed dimensions of a self-dual category

The signed ring is formed by the canonical spherical cover. Equality in
the Perron bound on the global dimension forces a tensor section.
-/

@[expose] public section
noncomputable section
namespace CatLib.SelfDualSphericalization

open CategoryTheory CategoryTheory.MonoidalCategory CatLib FusionCenter
open CatLib.CharacterProjector
set_option backward.isDefEq.respectTransparency false

variable {C : Type*} [Category* C] [Abelian C] [Linear ℂ C] [MonoidalCategory C]
    [RigidCategory C] [MonoidalPreadditive C] [IsFusionCategory ℂ C]
    [Fintype (SimpleClass C)] (sd : SelfDualSimples C)

attribute [local instance] monoidal abelian coverRigid coverMonoidalPreadditive coverFusion

/-- The positive dimension character gives positive global FP dimension. -/
theorem _root_.CatLib.fusionGlobalFPDim_pos : 0 < fusionGlobalFPDim (C := C) ℂ := by
  obtain ⟨χ,hχ⟩ := exists_positive_grothendieck_character (C := C)
  rw [ModularDimension.globalFPDim_of_character χ hχ]
  exact Finset.sum_pos' (fun _ _ => sq_nonneg _)
    ⟨fusionUnitClass ℂ, Finset.mem_univ _, sq_pos_of_pos (hχ _)⟩

/-- Every real signed character has codegree at most the global FP dimension.
Equality gives a spherical structure on the original category. -/
theorem signedCodegree_perron (a : SimpleClass C → ℝ) (unit : a (fusionUnitClass ℂ) = 1)
    (mult : ∀ i j, a i * a j = ∑ k, (signedCoefficient sd i j k : ℝ) * a k) :
    (∑ i, a i ^ 2) ≤ fusionGlobalFPDim (C := C) ℂ ∧
    ((∑ i, a i ^ 2) = fusionGlobalFPDim (C := C) ℂ → AdmitsSphericalStructure C) := by
  obtain ⟨χ,hχ⟩ := exists_positive_grothendieck_character (C := C)
  let d (i : SimpleClass C) := χ (GrothendieckRing.of i.rep)
  let N (i j k : SimpleClass C) := fusionMultiplicity ℂ i.rep j.rep k.rep
  let s := signedCoefficient sd
  have ordinary (i j : SimpleClass C) : d i * d j = ∑ k, (N i j k : ℝ) * d k := by
    dsimp only [d,N]
    rw [← map_mul, ← GrothendieckRing.of_tensor, GrothendieckRing.of_eq_sum_simples ℂ]
    simp [fusionMultiplicity,zsmul_eq_mul]
  have bound i j k : |s i j k| ≤ (N i j k : ℤ) := (signedCoefficient_bounds sd i j k).1
  have nonzero : ∃ i, (a i : ℂ) ≠ 0 := ⟨fusionUnitClass ℂ, by simp [unit]⟩
  have cmult (i j : SimpleClass C) : (a i : ℂ) * a j = ∑ k, (s i j k : ℂ) * a k := by
    exact_mod_cast mult i j
  have le (i : SimpleClass C) : |a i| ≤ d i := by
    simpa only [Complex.norm_real, Real.norm_eq_abs] using
      SignedDimension.norm_le N s d bound hχ ordinary (fun i => (a i : ℂ)) nonzero cmult i
  have leSq (i : SimpleClass C) : a i ^ 2 ≤ d i ^ 2 := by
    simpa only [sq_abs] using (sq_le_sq₀ (abs_nonneg _) (hχ i).le).mpr (le i)
  rw [ModularDimension.globalFPDim_of_character χ hχ]
  refine ⟨Finset.sum_le_sum (fun i _ => leSq i), fun eq => ?_⟩
  have sat (i : SimpleClass C) : |a i| = d i := by
    have e := (Finset.sum_eq_sum_iff_of_le (fun j _ => leSq j)).mp eq i (Finset.mem_univ _)
    exact le_antisymm (le i) ((sq_le_sq₀ (hχ i).le (abs_nonneg _)).mp (by simpa [sq_abs] using e.ge))
  obtain ⟨b,hb⟩ := SignedDimension.resign_of_abs_eq N s d bound hχ ordinary a sat mult
  let := FusionCategory.ofExisting ℂ C
  exact spherical_of_resigned sd b hb

include sd in
/-- If all simple objects are self-dual, every Galois conjugate of the
intrinsic global dimension is positive, and is strictly smaller than the
global FP dimension whenever the category admits no spherical structure. -/
theorem conjugate_dimension_bounds (s : ∀ i : SimpleClass C, i.rep ≅ (doubleDual C).obj i.rep)
    (σ : ℂ ≃ₐ[ℚ] ℂ) (hs : ¬ AdmitsSphericalStructure C) :
    let E := σ (categoricalDimOfIso ℂ s)
    E.im = 0 ∧ 0 < E.re ∧ E.re < fusionGlobalFPDim (C := C) ℂ := by
  classical
  let : Finite (SimpleClass (Cover sd)) := FiniteAbelianCategory.finite_simples (k := ℂ)
  let := Fintype.ofFinite (SimpleClass (Cover sd))
  let t (i : SimpleClass C) := (lift sd i.rep).1
  let x (i : SimpleClass C) := quantumDimension ℂ (t i).hom
  let a (i : SimpleClass C) := (σ (x i)).re
  let p := coverPivotal sd
  have dim (i : SimpleClass C) : pivotalDimension ℂ p (positive sd i) = x i :=
    coverPivotal_dimension sd (positive sd i)
  have real (i : SimpleClass C) : (a i : ℂ) = σ (x i) := by
    apply Complex.conj_eq_iff_re.mp
    rw [← dim]
    exact sphericalDimension_galois_real p (coverPivotal_spherical sd) σ _
  have ux : x (fusionUnitClass ℂ) = 1 := by
    rw [← dim]
    exact (congrArg (TensorCategory.unitEndEquiv (C := Cover sd) (k := ℂ)).symm
      (pivotalDimension_iso p (positiveUnitIso sd))).trans (pivotalDimension_unit p)
  have unit : a (fusionUnitClass ℂ) = 1 := by simp [a,ux]
  have mult (i j : SimpleClass C) : a i * a j = ∑ k, (signedCoefficient sd i j k : ℝ) * a k := by
    have raw : x i*x j = ∑ k, (signedCoefficient sd i j k : ℂ)*x k := by
      simpa [signedCoefficient,x,t] using dimension_product sd i j
    apply Complex.ofReal_injective
    simpa only [Complex.ofReal_mul, Complex.ofReal_sum, Complex.ofReal_intCast, real, map_mul,
      map_sum, map_intCast] using congrArg σ raw
  have rep (i : SimpleClass C) : squaredNormOfIso ℂ (s i) = (x i)^2 := by
    rw [squaredNormOfIso_independent ℂ (s i) (selfDualLift (sd i).some),squaredNorm_selfDualLift]
    have h : t i = selfDualLift (sd i).some := Iso.ext (comparison_simple sd i.rep (sd i).some)
    simp only [x,h]
  have base : categoricalDimOfIso ℂ s = ∑ i, squaredNormOfIso ℂ (s i) := by
    unfold categoricalDimOfIso
    congr 1
    ext i
    simp
  have val : σ (categoricalDimOfIso ℂ s) = ((∑ i, a i ^ 2 : ℝ) : ℂ) := by
    rw [base]
    simp only [rep,map_sum,map_pow,Complex.ofReal_sum,Complex.ofReal_pow,real]
  have pos : 0 < ∑ i, a i ^ 2 := Finset.sum_pos' (fun i _ => sq_nonneg _)
    ⟨fusionUnitClass ℂ, Finset.mem_univ _, by simp [unit]⟩
  have h := signedCodegree_perron sd a unit mult
  simp only [val,Complex.ofReal_im,Complex.ofReal_re]
  exact ⟨trivial,pos,lt_of_le_of_ne h.1 (fun eq => hs (h.2 eq))⟩

/-- Galois transport of codegree divisibility leaves the denominator fixed:
pull back its character first, then transport the projector dimension. -/
theorem conjugate_ordinary_codegree_quotient (σ : ℂ ≃ₐ[ℚ] ℂ)
    (χ : GrothendieckRing C →+* ℂ) (hn : codegree χ ≠ 0) :
    IsIntegral ℤ (σ (signedSquaredDimension sd) / codegree χ) := by
  let ρ := σ.symm.toRingEquiv.toRingHom.comp χ
  have coeff : codegree ρ = σ.symm (codegree χ) := by simp [codegree,ρ]
  have z : codegree ρ ≠ 0 := by simpa only [coeff,ne_eq,map_eq_zero] using hn
  have h := (ordinary_codegree_quotient_isIntegral sd ρ z).map (σ.toAlgHom.restrictScalars ℤ)
  change IsIntegral ℤ (σ (signedSquaredDimension sd / codegree ρ)) at h
  simpa only [map_div₀,coeff,AlgEquiv.apply_symm_apply] using h

/-- The central projector gives the ENO integral quotient for every conjugate
of the signed global dimension over the original Frobenius–Perron dimension. -/
theorem conjugate_perron_quotient (σ : ℂ ≃ₐ[ℚ] ℂ) :
    IsIntegral ℤ (σ (signedSquaredDimension sd) / (fusionGlobalFPDim (C := C) ℂ : ℂ)) := by
  obtain ⟨χ,hχ⟩ := exists_positive_grothendieck_character (C := C)
  let ρ := Complex.ofRealHom.comp χ
  have coeff : codegree ρ = (fusionGlobalFPDim (C := C) ℂ : ℂ) := by
    rw [ModularDimension.globalFPDim_of_character χ hχ]
    simp [ρ,codegree]
  have hn : codegree ρ ≠ 0 := by rw [coeff]; exact_mod_cast (fusionGlobalFPDim_pos (C := C)).ne'
  simpa only [coeff] using conjugate_ordinary_codegree_quotient sd σ ρ hn

/-- The signed dimension is the intrinsic categorical dimension in any
choice of double-dual lifts of the simples. -/
theorem signedSquaredDimension_eq (s : ∀ i : SimpleClass C, i.rep ≅ (doubleDual C).obj i.rep) :
    signedSquaredDimension sd = categoricalDimOfIso ℂ s := by
  let : Finite (SimpleClass (Cover sd)) := FiniteAbelianCategory.finite_simples (k := ℂ)
  let := Fintype.ofFinite (SimpleClass (Cover sd))
  exact mul_left_cancel₀ (by norm_num : (2:ℂ) ≠ 0)
    ((cover_dimension_eq_twice sd).symm.trans
      (globalPivotalDimension_twice sd _ (coverPivotal_dimension sd) s))

/-- At every embedding, the actual signed codegree of a nonspherical
self-dual category lies strictly between zero and the global FP dimension. -/
theorem conjugate_signed_dimension_bounds (σ : ℂ ≃ₐ[ℚ] ℂ) (hs : ¬ AdmitsSphericalStructure C) :
    (σ (signedSquaredDimension sd)).im = 0 ∧ 0 < (σ (signedSquaredDimension sd)).re ∧
      (σ (signedSquaredDimension sd)).re < fusionGlobalFPDim (C := C) ℂ := by
  let s (i : SimpleClass C) := (lift sd i.rep).1
  rw [signedSquaredDimension_eq sd s]
  exact conjugate_dimension_bounds sd s σ hs

end CatLib.SelfDualSphericalization
