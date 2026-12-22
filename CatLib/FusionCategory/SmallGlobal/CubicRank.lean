/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-22 20:47:31 +08:00
-/
module

public import CatLib.FusionCategory.SmallGlobal.CubicTrace
public import CatLib.FusionCategory.SmallGlobal.Quadratic
public import CatLib.FusionCategory.Codegree.CharacterRank

/-! # Rank and self-duality for spherical categories of dimension nine -/

@[expose] public section
noncomputable section
namespace CatLib.SmallGlobal
open CategoryTheory MonoidalCategory FusionCenter InducedUnit CharacterProjector Codegree
open scoped Classical ComplexConjugate IntermediateField
open IntermediateField
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 900000
variable {C : Type*} [Category* C] [FusionCategory ℂ C] [Fintype (SimpleClass C)]
local notation "L" => SimpleClass C
variable (P : PivotalStructure C) (hs : P.IsSpherical)
local notation "F" => (fusionGlobalFPDim (C := C) ℂ:ℂ)
local notation "d" => (fun i : SimpleClass C => pivotalDimension ℂ P (SimpleClass.rep i))
local notation "K" => ℚ⟮(fusionGlobalFPDim (C := C) ℂ:ℂ)⟯
local notation "D" => fusionGlobalFPDim (C := C) ℂ
local notation "E" => field P →ₐ[ℚ] ℂ
variable (dim : (∑ i : SimpleClass C, pivotalDimension ℂ P i.rep ^ 2) = (9:ℂ))
    (nw : ¬ IsWeaklyIntegralFusion (C := C) ℂ)
include hs dim nw

theorem nine_rank : Fintype.card (SimpleClass C) = 6 ∧ (∀ i : L, fusionDualClass ℂ i = i) ∧
    ∀ i : L, (∃ m : ℤ, fusionFPDim ℂ i.rep = m) → i = fusionUnitClass ℂ := by
  obtain ⟨deg,three,_⟩ := nine_field P hs dim nw
  choose τ ext using extend_complex_embedding (field P)
  let X (j : E) := (τ j).toRingHom.comp (pivotalCharacter P)
  have diffX : Function.Injective X := by
    intro i j e
    apply adjoin_algHom_ext ℚ
    rintro x ⟨l,rfl⟩
    let y : field P := ⟨_,mem P l⟩
    apply (ext i y).symm.trans
    refine Eq.trans ?_ (ext j y)
    simpa [X,y] using DFunLike.congr_fun e (GrothendieckRing.of l.rep)
  let := adjoin.finiteDimensional ((of_perron (C := C)).dn.choose.tower_top (A := ℚ))
  let J := K →ₐ[ℚ] ℂ
  let g : K := AdjoinSimple.gen ℚ F
  choose σ extσ using extend_complex_embedding K
  have ge (j : J) : σ j F = j g := extσ j g
  have inj : Function.Injective (fun j : J => σ j F) := by
    intro i j e
    simp only [ge] at e
    apply adjoin_algHom_ext ℚ
    rintro x (rfl : x = F)
    exact e
  let f := Complex.ofRealHom.comp (fusionFPCharacter (C := C) ℂ)
  let Y (j : J) := (σ j).toRingHom.comp f
  have cx (j : E) : dualCodegree (X j) = 9 := by
    have e := dualCodegree_conjugate_pivotal P hs (τ j).toRingEquiv
    rw [dim,map_ofNat] at e
    exact e
  have cy (j : J) : dualCodegree (Y j) = σ j F := fp_degree (σ j).toRingEquiv
  have sep (i : E) (j : J) : X i ≠ Y j := by
    intro h
    have e := cx i
    rw [h,cy,← map_ofNat (σ j) 9] at e
    exact nw ⟨9,by apply Complex.ofReal_injective; rw [Complex.ofReal_intCast,(σ j).injective e]; norm_num⟩
  have diff : Function.Injective (Sum.elim X Y) := by
    rintro (i|i) (j|j) h
    · exact congrArg Sum.inl (diffX h)
    · exact (sep i j h).elim
    · exact (sep j i h.symm).elim
    · exact congrArg Sum.inr (inj (by
        change σ i F = σ j F
        rw [← cy,← cy]
        exact congrArg dualCodegree h))
  have card : Fintype.card ((E) ⊕ J) = 6 := by
    unfold J
    rw [Fintype.card_sum,AlgHom.card,AlgHom.card,three,← degree_finrank (of_perron (C:=C)).dn.choose,
      deg]
  have six := le_antisymm (nine_rank_le P hs dim nw) (card ▸ row_bound _ diff)
  refine ⟨six,?_,?_⟩
  case refine_2 =>
    rintro i ⟨m,hm⟩
    by_contra ne
    let u := fusionUnitClass (C := C) ℂ
    have col := full_unit_column _ diff (card.trans six.symm) i
    have vac := full_unit_column _ diff (card.trans six.symm) u
    have val (j : J) : Y j (GrothendieckRing.of i.rep) = (fusionFPDim ℂ i.rep:ℂ) := by
      change σ j (fusionFPCharacter ℂ (GrothendieckRing.of i.rep) : ℂ) = _
      rw [fusionFPCharacter_of,hm,Complex.ofReal_intCast,map_intCast]
    have un (ψ : GrothendieckRing C →+* ℂ) : ψ (GrothendieckRing.of u.rep) = 1 := by
      rw [GrothendieckRing.of_iso (fusionUnitClassRepIso ℂ),GrothendieckRing.of_unit,map_one]
    rw [ite_eq_left (show u = fusionUnitClass ℂ from rfl)] at vac
    simp only [un,Fintype.sum_sum_type,Sum.elim_inl,Sum.elim_inr,cx,
      Finset.sum_const,Finset.card_univ,AlgHom.card,three,nsmul_eq_mul,Nat.cast_ofNat] at vac
    simp only [ite_eq_right ne,Fintype.sum_sum_type,Sum.elim_inl,Sum.elim_inr,cx,val] at col
    let z := ∑ j : E, X j (GrothendieckRing.of i.rep)
    have eq : z = -6 * (fusionFPDim ℂ i.rep:ℂ) := by
      simp_rw [← Finset.sum_div,div_eq_mul_inv] at col
      rw [← Finset.mul_sum] at col
      simp only [one_div] at vac
      unfold z
      linear_combination 9*col - 9*(fusionFPDim ℂ i.rep:ℂ)*vac
    have le : ‖z‖ ≤ ∑ _j : E, fusionFPDim ℂ i.rep :=
      (norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ => by
        simpa [X] using norm_galois_pivotalDimension_le P (τ j) i)
    have pos := fusionFPDim_rep_pos ℂ i
    rw [eq,norm_mul,norm_neg,Complex.norm_real,Real.norm_of_nonneg pos.le,
      Finset.sum_const,Finset.card_univ,AlgHom.card,three,nsmul_eq_mul] at le
    norm_num at le
    linarith
  apply self_dual_of_full_real _ diff (card.trans six.symm)
  rintro (j|j) i
  · simpa [X] using sphericalDimension_galois_real P hs (τ j) i.rep
  simp only [Y,f,Sum.elim_inr,RingHom.comp_apply,fusionFPCharacter_of]
  rw [fusionFPDim_eq_basedRing]
  exact (fusionBasedRingData ℂ).fpDim_totallyReal (fusionBasedRingData_isFusion ℂ).2 (σ j) _

end CatLib.SmallGlobal
