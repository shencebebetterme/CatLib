/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-19 02:28:53 +08:00
-/
module

public import CatLib.FusionCategory.Codegree.CharacterBound
public import CatLib.FusionCategory.Codegree.Rank
public import CatLib.NumberTheory.TraceGap
public import CatLib.FusionCategory.Dimension.Casimir
public import CatLib.FusionCategory.Dimension.SphericalPerronField

/-! # Bounding the Perron degree in integral spherical dimension -/

@[expose] public section
noncomputable section
namespace CatLib.Codegree
open CategoryTheory MonoidalCategory FusionCenter InducedUnit CharacterProjector
open scoped Classical ComplexConjugate IntermediateField
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1300000
variable {C : Type*} [Category* C] [FusionCategory ℂ C] [Fintype (SimpleClass C)]
local notation "L" => SimpleClass C
open IntermediateField
variable (P : PivotalStructure C) (hs : P.IsSpherical)
    {p : ℕ} (hp : 0 < p) (dim : (∑ i : SimpleClass C, pivotalDimension ℂ P i.rep ^ 2) = (p:ℂ))
local notation "F" => (fusionGlobalFPDim (C := C) ℂ:ℂ)

include hs in
theorem agree_on_perron (σ τ : ℂ ≃ₐ[ℚ] ℂ)
    (h : σ.toRingHom.comp (pivotalCharacter P) = τ.toRingHom.comp (pivotalCharacter P)) :
    σ F = τ F := by
  apply RingHom.mem_eqLocusField (f := σ.toRingHom) (g := τ.toRingHom) |>.mp
  apply globalFPDim_mem_sphericalDimensionField P hs
  intro i
  simpa using DFunLike.congr_fun h (GrothendieckRing.of i.rep)

include hp dim hs

/-- Count all spherical conjugates, even when several of them agree on the
Perron field. Only the positive character family needs trace weights. -/
theorem joint_degree_bound (ne : F ≠ p) {I : Type*} [Fintype I]
    (τ : I → (ℂ ≃ₐ[ℚ] ℂ))
    (diffX : Function.Injective fun i => (τ i).toRingHom.comp (pivotalCharacter P)) :
    11 * Fintype.card I + 15 * degree F < 11*p := by
  have int := (of_perron (C := C)).dn.choose
  let := adjoin.finiteDimensional (int.tower_top (A := ℚ))
  let K := ℚ⟮F⟯
  let J := K →ₐ[ℚ] ℂ
  let g : K := AdjoinSimple.gen ℚ F
  choose σ ext using extend_complex_embedding K
  have ge (j : J) : σ j F = j g := ext j g
  have inj : Function.Injective (fun j : J => σ j F) := by
    intro i j e
    simp only [ge] at e
    apply adjoin_algHom_ext ℚ
    rintro x (rfl : x = F)
    exact e
  obtain ⟨χ,pos⟩ := exists_positive_grothendieck_character (C := C)
  let ψ := Complex.ofRealHom.comp χ
  have fp : dualCodegree ψ = F := by
    rw [ModularDimension.globalFPDim_of_character χ pos]
    simp [dualCodegree,ψ,ModularDimension.character_rightDual χ pos,pow_two]
  let X (j : I) := (τ j).toRingHom.comp (pivotalCharacter P)
  let Y (j : J) := (σ j).toRingHom.comp ψ
  have cx (j : I) : dualCodegree (X j) = p := by
    have e := dualCodegree_conjugate_pivotal P hs (τ j).toRingEquiv
    rw [dim,map_natCast] at e
    exact e
  have cy (j : J) : dualCodegree (Y j) = σ j F := by
    rw [← fp]
    simp [dualCodegree,Y]
  have sep (i : I) (j : J) : X i ≠ Y j := by
    intro h
    have e := cx i
    rw [h,cy,← map_natCast (σ j) p] at e
    exact ne ((σ j).injective e)
  have diff : Function.Injective (Sum.elim X Y) := by
    rintro (i|i) (j|j) h
    · exact congrArg Sum.inl (diffX h)
    · exact (sep i j h).elim
    · exact (sep j i h.symm).elim
    · exact congrArg Sum.inr (inj (by
        change σ i F = σ j F
        rw [← cy,← cy]
        exact congrArg dualCodegree h))
  let w (j : J) := (p:ℝ)/(dualCodegree (Y j)).re
  have wp (j : J) : 0 < w j := div_pos (by positivity) (dualCodegree_positive _)
  have val (j : J) : (w j:ℂ) = σ j (p/F) := by
    have r : ((dualCodegree (Y j)).re:ℂ) = dualCodegree (Y j) := by
      rw [dualCodegree_eq_sum_normSq,Complex.ofReal_re]
    unfold w
    rw [Complex.ofReal_div,Complex.ofReal_natCast,r,cy,map_div₀,map_natCast]
  have nz : F ≠ 0 := of_perron.ne
  have b := character_bound (Sum.elim X Y) diff (Sum.elim (fun _ => (1:ℝ)) w) p (by
    rintro (j|j)
    · simp [cx]
    · simp only [Sum.elim_inr,val,cy,map_div₀,map_natCast]
      exact div_mul_cancel₀ _ ((map_ne_zero (σ j)).mpr nz))
  have bound : (Fintype.card I:ℝ) + ∑ j, w j ≤ p := by simpa [Fintype.sum_sum_type] using b
  have wi (j : J) : IsIntegral ℤ (w j:ℂ) := by
    have q := dimension_div_perron (fun i => P.iso.app i.rep)
    rw [intrinsic_eq_spherical _ P hs,dim] at q
    rw [val]
    exact q.map (σ j).toRingHom.toIntAlgHom
  have gap := stable_trace_gap (s := Finset.univ) w (Finset.univ_nonempty_iff.mpr
    ⟨K.val⟩) (fun j _ => wp j) (fun j _ h => ne (by
      have e := val j
      rw [h,Complex.ofReal_one] at e
      exact ((div_eq_one_iff_eq nz).mp ((map_eq_one_iff (σ j) (σ j).injective).mp e.symm)).symm))
    (fun j _ => wi j) (by
      intro τ
      let π : Equiv.Perm J := ⟨fun j => τ.toAlgHom.comp j,fun j => τ.symm.toAlgHom.comp j,
        fun j => by ext; simp,fun j => by ext; simp⟩
      refine ⟨π,fun _ => by simp,fun j => ?_⟩
      simp only [val,map_div₀,map_natCast,ge]
      rfl)
  rw [Finset.card_univ] at gap
  have e : 11*(Fintype.card I:ℝ) + 15*(Fintype.card J:ℝ) < 11*p := by linarith
  have card : Fintype.card J = degree F := by rw [degree_finrank int];exact AlgHom.card ℚ K ℂ
  rw [card] at e
  exact_mod_cast e

theorem perron_degree_bound (ne : F ≠ p) : 26 * degree F < 11*p := by
  have int := (of_perron (C := C)).dn.choose
  let := adjoin.finiteDimensional (int.tower_top (A := ℚ))
  let K := ℚ⟮F⟯
  choose σ ext using extend_complex_embedding K
  have b := joint_degree_bound P hs hp dim ne σ (by
    intro i j e
    apply adjoin_algHom_ext ℚ
    rintro x (rfl : x = F)
    exact (ext i (AdjoinSimple.gen ℚ F)).symm.trans
      ((agree_on_perron P hs _ _ e).trans (ext j (AdjoinSimple.gen ℚ F))))
  rw [AlgHom.card,← degree_finrank int] at b
  omega

end CatLib.Codegree
