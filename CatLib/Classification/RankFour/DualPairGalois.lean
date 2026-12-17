/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-08 20:54:02 +08:00
-/
module

public import CatLib.Classification.RankFour.DualPairSpherical
public import CatLib.FusionCategory.Sphericalization.PerronConjugate
public import CatLib.NumberTheory.FixedIntegers

/-! # The two real formal codegrees of a rank-four dual-pair table -/

@[expose] public section
noncomputable section
namespace CatLib.RankFour
open CategoryTheory CategoryTheory.MonoidalCategory FusionCenter CharacterProjector DualPairCover
open scoped Classical
set_option backward.isDefEq.respectTransparency false
variable {C : Type*} [Category* C] [FusionCategory ℂ C] [Fintype (SimpleClass C)]

/-- A spherical character is a real row of the ordinary dual-pair table,
with mass equal to the intrinsic global dimension. -/
private theorem pivotal_real_row (x : Fin 4 ≃ SimpleClass C) (u : x 0 = fusionUnitClass ℂ)
    (dual : ∀ i, fusionDualClass ℂ (x i) = x (pairDual i))
    (O : PairForm) (tab : ∀ i j k, (categoryTable ℂ x i j k : ℤ) = O.table i j k)
    (p : PivotalStructure C) (hs : p.IsSpherical)
    (s : ∀ i : SimpleClass C, i.rep ≅ (doubleDual C).obj i.rep) :
    ∃ r : PairForm.RealRow O, (r.mass : ℂ) = categoricalDimOfIso ℂ s := by
  let v (i : Fin 4) := pivotalDimension ℂ p (x i).rep
  have pair : v 3 = v 2 := by
    have h := (pivotalDimension_dual_conj p (x 2)).trans (sphericalDimension_real p hs (x 2).rep)
    rw [dual] at h; exact h
  have unit : v 0 = 1 := by
    dsimp [v]; rw [u]
    exact (congrArg _ (pivotalDimension_iso p (fusionUnitClassRepIso ℂ))).trans (pivotalDimension_unit p)
  have vec : v = ![1,v 1,v 2,v 2] := by
    funext i; fin_cases i <;> first | exact unit | rfl | exact pair
  have h : O.Row (v 1) (v 2) := by
    intro i j
    rw [←vec]
    have rule := congrArg (pivotalCharacter p) (categoryTable_grothendieck_mul ℂ x i j)
    have coeff (k) : (categoryTable ℂ x i j k : ℂ) = O.table i j k :=
      (congrArg ((↑) : ℤ → ℂ) (tab i j k)).trans (dualPairTable_intCast ..)
    simpa only [map_mul, map_sum, zsmul_eq_mul, map_intCast, map_natCast, Int.cast_natCast, pivotalCharacter_of,
      coeff, v] using rule
  obtain ⟨row, rv, rw'⟩ := O.real_row h
  refine ⟨⟨_, _, row⟩, ?_⟩
  rw [intrinsic_eq_spherical s p hs, ←x.sum_comp]
  change ((1+(v 1).re^2+2*(v 2).re^2 : ℝ) : ℂ) = ∑ i, v i^2
  push_cast
  rw [rv,rw',Fin.sum_univ_four,unit,pair]; ring

/-- In the dual-pair case the intrinsic global dimension always has a
conjugate equal to the Perron dimension. If the latter is irrational,
its two embeddings exhaust the masses of real character rows. -/
theorem dualPair_conjugate_dimension (x : Fin 4 ≃ SimpleClass C) (u : x 0 = fusionUnitClass ℂ)
    (dual : ∀ i, fusionDualClass ℂ (x i) = x (pairDual i))
    (s : ∀ i : SimpleClass C, i.rep ≅ (doubleDual C).obj i.rep) :
    ∃ σ : ℂ ≃ₐ[ℚ] ℂ, σ (categoricalDimOfIso ℂ s) = (fusionGlobalFPDim (C := C) ℂ : ℂ) := by
  let D := fusionGlobalFPDim (C := C) ℂ
  by_cases fixed : ∀ σ : ℂ ≃ₐ[ℚ] ℂ, σ (D : ℂ) = D
  · obtain ⟨z, hz⟩ := integer_of_fixed_complex
      ((globalFPDim_integral C).map (IsScalarTower.toAlgHom ℤ ℝ ℂ)) fixed
    change (z : ℂ) = (D : ℂ) at hz
    have weak : IsWeaklyIntegralFusion (C := C) ℂ := ⟨z, by exact_mod_cast hz.symm⟩
    obtain ⟨t, ht⟩ := IntrinsicSphericalization.pseudoUnitary_of_weaklyIntegral weak
    exact ⟨AlgEquiv.refl, (categoricalDimOfIso_independent ℂ s t).trans ht⟩
  push Not at fixed
  obtain ⟨τ, moved⟩ := fixed
  obtain ⟨O, tab⟩ := exists_ordinary_form C x u dual
  obtain ⟨v,w,_,_,row,dim,_⟩ := ordinary_coordinates C x u dual O tab
  let r : PairForm.RealRow O := ⟨v,w,row⟩
  have fp : D = r.mass := dim
  obtain ⟨p, hs⟩ := spherical_of_dualPair_numbering x u dual
  obtain ⟨b, intrinsic⟩ := pivotal_real_row x u dual O tab p hs s
  by_cases same : b.mass = r.mass
  · exact ⟨AlgEquiv.refl, intrinsic.symm.trans (congrArg ((↑) : ℝ → ℂ) (same.trans fp.symm))⟩
  let r' := r.gal τ.toRingEquiv
  have gc : (r'.mass : ℂ) = τ (D : ℂ) := (r.gal_mass τ.toRingEquiv).trans (congrArg τ (congrArg ((↑) : ℝ → ℂ) fp.symm))
  have diff : r.mass ≠ r'.mass := fun h => moved (gc.symm.trans (congrArg ((↑) : ℝ → ℂ) (h.symm.trans fp.symm)))
  have coords {a : PairForm.RealRow O} (ne : r.mass ≠ a.mass) : r.v ≠ a.v ∨ r.w ≠ a.w := by
    by_contra! eq
    exact ne (by simp only [PairForm.RealRow.mass,eq.1,eq.2])
  have h := r.reciprocal b (coords (Ne.symm same))
  have h' := r.reciprocal r' (coords diff)
  have inv : b.mass⁻¹ = r'.mass⁻¹ := by simp only [one_div] at h h'; linarith
  have eq := congrArg ((↑) : ℝ → ℂ) (inv_injective inv)
  exact ⟨τ.symm, τ.symm_apply_eq.mpr (intrinsic.symm.trans (eq.trans gc))⟩

end CatLib.RankFour
