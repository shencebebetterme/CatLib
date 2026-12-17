/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-07 16:55:53 +08:00
-/
module

public import CatLib.TensorCategory.Basic

public import CatLib.Classification.RankThree.Cubic.IndicatorValues
public import CatLib.Classification.RankThree.Moments.SignMoments
public import CatLib.Classification.RankThree.SphericalCover.SignedSpectrum

/-! # The cubic rank-three obstruction on the canonical spherical cover -/

@[expose] public section
open CatLib.FusionCenter
noncomputable section
namespace CatLib.RankThree
open CategoryTheory CatLib SelfDualSphericalization
open RankTwo IntermediateField Matrix
open scoped Matrix IntermediateField
set_option backward.isDefEq.respectTransparency false
open scoped CatLib.SelfDualSphericalization.Cover
attribute [local instance] centerRigid
variable {C : Type*} [Category* C] [FusionCategory ℂ C] [Fintype (SimpleClass C)]

/-- The twelve forced constituents and their mass in the squared-twist measure
of the spherical cover. -/
theorem cubic_twelve_constituents (P : Parameters) (hc : P.IsCubic)
    (e : Fin 3 ≃ SimpleClass C) (hu : e 0 = fusionUnitClass ℂ)
    (ht : categoryTable ℂ e = selfDualTable P.k P.l P.m P.n) :
    let sd := selfDualSimples_of_table e hu ht
    let E := Cover sd
    letI : Finite (SimpleClass E) := FiniteAbelianCategory.finite_simples (k := ℂ)
    letI := Fintype.ofFinite (SimpleClass E)
    letI := fusionCategory_center ℂ E
    letI : Finite (SimpleClass (Center E)) := FiniteAbelianCategory.finite_simples (k := ℂ)
    letI := Fintype.ofFinite (SimpleClass (Center E))
    let p := coverPivotal sd
    let h := coverPivotal_spherical sd
    let K := ℚ⟮(fusionGlobalFPDim (C := C) ℂ : ℂ)⟯
    let δ := liftDimension sd e ⬝ᵥ liftDimension sd e
    ∀ (σ : Fin 3 ≃ (K →ₐ[ℚ] ℂ)) (τ : Fin 3 → (ℂ ≃ₐ[ℚ] ℂ)), (∀ i (x : K), τ i x = σ i x) →
    ∃ S : Finset (SimpleClass (Center E)), S.card = 12 ∧
      (∀ b ∈ S, centerTwistSquare p h b = 1) ∧
      ∑ b ∈ S, centerWeight p b = (1-2*(P.b:ℂ)/P.c + ∑ i, (τ i δ)⁻¹^2)/2 := by
  intro sd E p h K δ σ τ hτ
  let : Finite (SimpleClass E) := FiniteAbelianCategory.finite_simples (k := ℂ)
  let := Fintype.ofFinite (SimpleClass E)
  let := fusionCategory_center ℂ E
  let : Finite (SimpleClass (Center E)) := FiniteAbelianCategory.finite_simples (k := ℂ)
  let := Fintype.ofFinite (SimpleClass (Center E))
  obtain ⟨T, card, twist, mass⟩ := sign_forced_sector sd (signedInducedUnit_positive sd e hu P hc ht)
  obtain ⟨B, _⟩ := signedInducedUnitSpectrum sd e hu P hc ht σ τ hτ
  have six : (inducedUnitSupport (C := E)).card = 6 := by simpa using (Fintype.card_congr B).symm
  refine ⟨T, by simpa [six] using card, twist, ?_⟩
  rw [mass, signedInducedUnit_weight sd e hu P hc ht σ τ hτ]
  ring

/-- For a cubic categorification only the cyclotomicity of the six even
induction moments remains as an input. The sign trace and forced mass are
computed on the canonical cover. -/
theorem cubic_parameters_of_induction_cyclotomic (P : Parameters) (hc : P.IsCubic)
    (e : Fin 3 ≃ SimpleClass C) (hu : e 0 = fusionUnitClass ℂ)
    (ht : categoryTable ℂ e = selfDualTable P.k P.l P.m P.n) :
    let sd := selfDualSimples_of_table e hu ht
    let E := Cover sd
    letI : Finite (SimpleClass E) := FiniteAbelianCategory.finite_simples (k := ℂ)
    letI := Fintype.ofFinite (SimpleClass E)
    letI := fusionCategory_center ℂ E
    letI : Finite (SimpleClass (Center E)) := FiniteAbelianCategory.finite_simples (k := ℂ)
    letI := Fintype.ofFinite (SimpleClass (Center E))
    let p := coverPivotal sd
    let h := coverPivotal_spherical sd
    (∀ r, 1 ≤ r → r ≤ 6 → ∀ b, normalizedInductionTrace p h r b ∈ indicatorField ℂ r) →
    P.k = 1 ∧ P.l = 1 ∧ P.m+P.n = 1 := by
  intro sd E p h fields
  let : Finite (SimpleClass E) := FiniteAbelianCategory.finite_simples (k := ℂ)
  let := Fintype.ofFinite (SimpleClass E)
  let := fusionCategory_center ℂ E
  let : Finite (SimpleClass (Center E)) := FiniteAbelianCategory.finite_simples (k := ℂ)
  let := Fintype.ofFinite (SimpleClass (Center E))
  obtain ⟨σ, τ, hτ, _⟩ := three_complex_lifts _ (P.codegreeField_finrank hc (fp_codegree_root e P ht))
  obtain ⟨S, _, support, mass⟩ := cubic_twelve_constituents P hc e hu ht σ τ hτ
  apply cubic_classification_of_signed_sector e hu P hc ht (fun r hr h' b j => fields r hr h' _)
    (fun r _ _ => ?_) S support σ τ hτ mass
  exact (congrArg (fun i => normalizedInductionTrace p h r ((simpleClasses sd) (true, i))) hu).trans
    (normalizedInductionTrace_sign sd r)

/-- Proposition 4.3. Any complex fusion category with cubic rank-three
fusion rules has the even SU(2)₅ coefficients up to interchanging X and Y. -/
theorem cubic_category_parameters (P : Parameters) (hc : P.IsCubic)
    (e : Fin 3 ≃ SimpleClass C) (hu : e 0 = fusionUnitClass ℂ)
    (ht : categoryTable ℂ e = selfDualTable P.k P.l P.m P.n) :
    P.k = 1 ∧ P.l = 1 ∧ P.m + P.n = 1 := by
  let sd := selfDualSimples_of_table e hu ht
  let E := Cover sd
  let : Finite (SimpleClass E) := FiniteAbelianCategory.finite_simples (k := ℂ)
  let := Fintype.ofFinite (SimpleClass E)
  let := fusionCategory_center ℂ E
  let : Finite (SimpleClass (Center E)) := FiniteAbelianCategory.finite_simples (k := ℂ)
  let := Fintype.ofFinite (SimpleClass (Center E))
  apply cubic_parameters_of_induction_cyclotomic P hc e hu ht
  intro r _ _ b
  exact normalizedInductionTrace_mem_indicatorField _ _ r b

end CatLib.RankThree
