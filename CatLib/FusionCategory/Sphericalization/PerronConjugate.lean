/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-08 20:43:20 +08:00
-/
module

public import CatLib.FusionCategory.Sphericalization.IntrinsicDNumber
public import CatLib.FusionCategory.Dimension.Casimir
public import CatLib.FusionCategory.Dimension.SphericalPerron
public import CatLib.FusionCategory.Dimension.GaloisConjugate

/-! # The Perron bound on conjugates of the intrinsic dimension

The signed character of the sphericalization computes every conjugate of
the global dimension, including when duality permutes the simples. This
gives the normalization (3.1) before any rank or sphericality assumption.
-/

@[expose] public section
noncomputable section
namespace CatLib.IntrinsicSphericalization
open CategoryTheory CatLib.FusionCenter CatLib.RankFour.DualPairCover
open scoped Classical
set_option backward.isDefEq.respectTransparency false

variable {C : Type*} [Category* C] [FusionCategory ℂ C] [Fintype (SimpleClass C)]
attribute [local instance] monoidal abelian coverRigid coverMonoidalPreadditive coverFusion coverFusionCategory

/-- Every conjugate of each simple lift dimension is real and has absolute
value at most the Frobenius–Perron dimension of the underlying simple. -/
theorem conjugate_simpleDimension_perron (σ : ℂ ≃ₐ[ℚ] ℂ) (i : SimpleClass C) :
    ((σ (simpleDimension C i)).re : ℂ) = σ (simpleDimension C i) ∧
    ‖σ (simpleDimension C i)‖ ≤ fusionFPDim ℂ i.rep := by
  let _ := Fintype.ofEquiv (Bool × SimpleClass C) (simpleClasses C)
  have liftDim : pivotalDimension ℂ (coverPivotal C) (positive C i) = simpleDimension C i :=
    coverPivotal_dimension C (positive C i)
  refine ⟨Complex.conj_eq_iff_re.mp (liftDim ▸ sphericalDimension_galois_real
    (coverPivotal C) (coverPivotal_spherical C) σ (positive C i)), ?_⟩
  let N (a b k : SimpleClass C) := fusionMultiplicity ℂ a.rep b.rep k.rep
  let s := signedCoefficient C
  obtain ⟨pos, mult⟩ := fusionFPDim_simple_character (C := C)
  apply SignedDimension.norm_le N s _ (fun a b k => (signedCoefficient_bounds C a b k).1)
    pos mult (fun a => σ (simpleDimension C a))
    ⟨fusionUnitClass ℂ, by simp [simpleDimension_unit]⟩ _ i
  intro a b
  simpa [s] using congrArg σ (simpleDimension_product C a b)

/-- Every conjugate of the intrinsic global dimension is real, positive,
and bounded above by the global Frobenius–Perron dimension. -/
theorem conjugate_intrinsicDimension_bounds
    (e : ∀ i : SimpleClass C, i.rep ≅ (doubleDual C).obj i.rep) (σ : ℂ ≃ₐ[ℚ] ℂ) :
    let z := σ (categoricalDimOfIso ℂ e)
    (z.re : ℂ) = z ∧ 0 < z.re ∧ z.re ≤ fusionGlobalFPDim (C := C) ℂ := by
  let a (i : SimpleClass C) := (σ (simpleDimension C i)).re
  have real i : (a i : ℂ) = σ (simpleDimension C i) := (conjugate_simpleDimension_perron σ i).1
  have val : σ (categoricalDimOfIso ℂ e) = ((∑ i, a i ^ 2 : ℝ) : ℂ) := by
    rw [intrinsicDimension_eq_sum C e, map_sum, Complex.ofReal_sum]
    simp only [map_pow, Complex.ofReal_pow, real]
  simp only [val, Complex.ofReal_re]
  refine ⟨trivial, Finset.sum_pos' (fun i _ => sq_nonneg _)
    ⟨fusionUnitClass ℂ, Finset.mem_univ _, by simp [a, simpleDimension_unit]⟩, ?_⟩
  rw [fusionGlobalFPDim_eq_sum]
  apply Finset.sum_le_sum
  intro i _
  have bound := (conjugate_simpleDimension_perron σ i).2
  rw [← real i, Complex.norm_real, Real.norm_eq_abs] at bound
  simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) bound 2

/-- In a pseudo-unitary category every positive lift attains its Perron bound. -/
theorem simpleDimension_eq_fpDim_of_pseudoUnitary (pu : IsPseudoUnitary C) (i : SimpleClass C) :
    simpleDimension C i = (fusionFPDim ℂ i.rep : ℂ) := by
  obtain ⟨e, he⟩ := pu
  let d (i : SimpleClass C) := fusionFPDim ℂ i.rep
  let a (i : SimpleClass C) := (simpleDimension C i).re
  have pos (i : SimpleClass C) : 0 < a i := by
    obtain ⟨r, hr, eq⟩ := positive_rep (C := C) i
    change simpleDimension C i = (r : ℂ) at eq
    simpa [a, eq] using hr
  have real (i) : (a i : ℂ) = simpleDimension C i :=
    (conjugate_simpleDimension_perron (AlgEquiv.refl : ℂ ≃ₐ[ℚ] ℂ) i).1
  have le (i) : a i ≤ d i := by
    have h : ‖simpleDimension C i‖ ≤ d i :=
      (conjugate_simpleDimension_perron (AlgEquiv.refl : ℂ ≃ₐ[ℚ] ℂ) i).2
    rwa [← real i, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (pos i)] at h
  have sum : ∑ i, a i ^ 2 = ∑ i, d i ^ 2 := by
    apply Complex.ofReal_injective
    simpa only [intrinsicDimension_eq_sum C e, fusionGlobalFPDim_eq_sum, Complex.ofReal_sum, Complex.ofReal_pow,
      real, d] using he
  have eq (i) : a i = d i := by
    have sat := (Finset.sum_eq_sum_iff_of_le (fun j _ => pow_le_pow_left₀ (pos j).le (le j) 2)).mp
      sum i (Finset.mem_univ _)
    exact (sq_eq_sq₀ (pos i).le (fusionFPDim_simple_character.1 i).le).mp sat
  exact (real i).symm.trans (congrArg Complex.ofReal (eq i))

/-- If the intrinsic and Frobenius–Perron dimensions agree, all positive
lifts have their Frobenius–Perron dimensions and their tensor products
have no negative summands. This supplies a spherical structure. -/
theorem positive_spherical_of_pseudoUnitary (pu : IsPseudoUnitary C) :
    ∃ p : PivotalStructure C, p.IsSpherical ∧ ∀ i : SimpleClass C,
      ∃ a : ℝ, 0 < a ∧ pivotalDimension ℂ p i.rep = (a : ℂ) := by
  let d (i : SimpleClass C) := fusionFPDim ℂ i.rep
  have real (i) : (d i : ℂ) = simpleDimension C i :=
    (simpleDimension_eq_fpDim_of_pseudoUnitary pu i).symm
  have mult (i j) : d i * d j = ∑ k, (signedCoefficient C i j k : ℝ) * d k := by
    apply Complex.ofReal_injective
    simpa only [Complex.ofReal_mul, Complex.ofReal_sum, Complex.ofReal_intCast, real]
      using simpleDimension_product C i j
  apply BalancedCover.positive_spherical_of_positive_channels
  intro i j l
  have zero : ∑ k : SimpleClass C,
      (((fusionMultiplicity ℂ i.rep j.rep k.rep : ℝ) - (signedCoefficient C i j k : ℝ)) * d k) = 0 := by
    simp_rw [sub_mul]
    rw [Finset.sum_sub_distrib, ← mult, ← fusionFPDim_simple_character.2 i j]
    exact sub_self _
  have leCoeff (k) : (signedCoefficient C i j k : ℝ) ≤ fusionMultiplicity ℂ i.rep j.rep k.rep := by
    exact_mod_cast (le_abs_self _).trans (signedCoefficient_bounds C i j k).1
  have term := (Finset.sum_eq_zero_iff_of_nonneg (fun k _ =>
    mul_nonneg (sub_nonneg.mpr (leCoeff k)) (fusionFPDim_simple_character.1 k).le)).mp zero l (Finset.mem_univ _)
  have pure := sub_eq_zero.mp ((mul_eq_zero.mp term).resolve_right (fusionFPDim_simple_character.1 l).ne')
  have same : (fusionMultiplicity ℂ i.rep j.rep l.rep : ℤ) = signedCoefficient C i j l := by exact_mod_cast pure
  have total := signMultiplicity_add C i j l
  unfold signedCoefficient at same
  omega

/-- In particular every pseudo-unitary fusion category admits a spherical structure. -/
theorem spherical_of_pseudoUnitary (pu : IsPseudoUnitary C) : AdmitsSphericalStructure C := by
  obtain ⟨p,hs,_⟩ := positive_spherical_of_pseudoUnitary pu
  exact ⟨p,hs⟩

/-- If a Galois conjugate of the intrinsic dimension attains the Perron
bound, the original monoidal category admits a spherical structure. -/
theorem spherical_of_conjugate_dimension
    (e : ∀ i : SimpleClass C, i.rep ≅ (doubleDual C).obj i.rep)
    (σ : ℂ ≃ₐ[ℚ] ℂ) (he : σ (categoricalDimOfIso ℂ e) = (fusionGlobalFPDim (C := C) ℂ : ℂ)) :
    AdmitsSphericalStructure C := by
  have pu := pseudoUnitary_conjugate_of_dimension σ e he
  let := FusionCategory.conjugate (C := C) σ.toRingEquiv
  exact spherical_of_pseudoUnitary pu

/-- Weak integrality makes the original category pseudo-unitary. -/
theorem pseudoUnitary_of_weaklyIntegral (hw : IsWeaklyIntegralFusion (C := C) ℂ) :
    IsPseudoUnitary C := by
  obtain ⟨p, hs⟩ := RankFour.DualPairCover.spherical_of_weaklyIntegral C hw
  let e := FusionCenter.simpleDoubleDualIso (C := C) ℂ
  refine ⟨e, ?_⟩
  rw [intrinsic_eq_spherical e p hs, fusionGlobalFPDim_eq_sum, Complex.ofReal_sum]
  apply Finset.sum_congr rfl
  intro i _
  let z := pivotalDimension ℂ p i.rep
  have real : (z.re : ℂ) = z := Complex.conj_eq_iff_re.mp (sphericalDimension_real p hs _)
  have norm := norm_pivotalDimension_eq_of_weaklyIntegral p hs hw i
  change ‖z‖ = _ at norm
  change z ^ 2 = _
  rw [← real, ← Complex.ofReal_pow]
  rw [← real, Complex.norm_real, Real.norm_eq_abs] at norm
  exact congrArg ((↑) : ℝ → ℂ) ((sq_abs _).symm.trans (congrArg (· ^ 2) norm))

/-- The dichotomy (3.1). Either a scalar conjugate is pseudo-unitary and
the category is spherical, or some embedding maximizes the dimension and
every embedding has dimension strictly smaller than the Perron dimension. -/
theorem pseudoUnitary_or_maximal_conjugate
    (e : ∀ i : SimpleClass C, i.rep ≅ (doubleDual C).obj i.rep) :
    (AdmitsSphericalStructure C ∧ ∃ σ : ℂ ≃ₐ[ℚ] ℂ,
      letI := FusionCategory.conjugate (C := C) σ.toRingEquiv
      IsPseudoUnitary C) ∨
    ∃ γ : ℂ ≃ₐ[ℚ] ℂ, ∀ σ : ℂ ≃ₐ[ℚ] ℂ,
      (σ (categoricalDimOfIso ℂ e)).re ≤ (γ (categoricalDimOfIso ℂ e)).re ∧
      (σ (categoricalDimOfIso ℂ e)).re < fusionGlobalFPDim (C := C) ℂ := by
  let E := categoricalDimOfIso ℂ e
  by_cases h : ∃ σ : ℂ ≃ₐ[ℚ] ℂ, σ E = (fusionGlobalFPDim (C := C) ℂ : ℂ)
  · obtain ⟨σ, he⟩ := h
    exact Or.inl ⟨spherical_of_conjugate_dimension e σ he, σ,
      pseudoUnitary_conjugate_of_dimension σ e he⟩
  let orbit := Set.range (fun σ : ℂ ≃ₐ[ℚ] ℂ => σ E)
  have int : IsIntegral ℚ E := (intrinsicDimension_isIntegral e).tower_top (A := ℚ)
  have finite : orbit.Finite := by
    apply ((minpoly ℚ E).rootSet_finite ℂ).subset
    rintro _ ⟨σ, rfl⟩
    apply (minpoly.monic int).mem_rootSet.mpr
    rw [Polynomial.aeval_algHom_apply]
    simp [minpoly.aeval]
  have mem (σ : ℂ ≃ₐ[ℚ] ℂ) : σ E ∈ finite.toFinset := finite.mem_toFinset.mpr ⟨σ, rfl⟩
  obtain ⟨z, hz, max⟩ := Finset.exists_max_image finite.toFinset Complex.re
    ⟨_, mem (AlgEquiv.refl : ℂ ≃ₐ[ℚ] ℂ)⟩
  obtain ⟨γ, rfl⟩ := finite.mem_toFinset.mp hz
  refine Or.inr ⟨γ, fun σ => ⟨max _ (mem σ), ?_⟩⟩
  obtain ⟨real, _, bound⟩ := conjugate_intrinsicDimension_bounds e σ
  exact bound.lt_of_ne (fun eq => h ⟨σ, real.symm.trans (congrArg ((↑) : ℝ → ℂ) eq)⟩)

end CatLib.IntrinsicSphericalization
