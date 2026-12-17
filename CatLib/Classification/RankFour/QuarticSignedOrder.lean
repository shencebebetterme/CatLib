/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-07 22:17:07 +08:00
-/
module

public import CatLib.TensorCategory.Basic

public import CatLib.NumberTheory.OrderUnit
public import CatLib.Classification.RankFour.QuarticIndicatorMoments
public import CatLib.FusionCategory.Dimension.GlobalDNumber
public import CatLib.FusionCategory.Sphericalization.DimensionComparison

/-! # Codegree quotients and the unit-coefficient functional

Central induction realizes the quotients with numerator E in the signed
character order. Its algebraic units can be inverted within that order.
The weighted trace is integral there, including after a Galois translate
of E. These facts give the pairing used in the biquadratic branch of §9.
-/

@[expose] public section
noncomputable section
namespace CatLib.RankFour
open CategoryTheory CatLib SelfDualSphericalization CharacterProjector FusionCenter
open scoped Classical
set_option backward.isDefEq.respectTransparency false

open scoped CatLib.SelfDualSphericalization.Cover

variable {C : Type*} [Category* C] [FusionCategory ℂ C]
    [Fintype (SimpleClass C)] (sd : SelfDualSimples C)

local instance : Fintype (SimpleClass (Cover sd)) := Fintype.ofEquiv (Bool × SimpleClass C) (simpleClasses sd)

def signedOrder : Subring ℂ := (pivotalCharacter (coverPivotal sd)).range

private theorem dimension_mem_signedOrder (Y : Cover sd) :
    pivotalDimension ℂ (coverPivotal sd) Y ∈ signedOrder sd :=
  ⟨GrothendieckRing.of Y,pivotalCharacter_of ..⟩

theorem signed_codegree_unit_mem (σ : ℂ ≃ₐ[ℚ] ℂ) :
    signedSquaredDimension sd / σ (signedSquaredDimension sd) ∈ signedOrder sd := by
  obtain ⟨Y,dim⟩ := sphericalGlobalDimension_galois_quotient_dimension
    (coverPivotal sd) (coverPivotal_spherical sd) σ
  rw [cover_dimension_eq_twice] at dim
  have member := dimension_mem_signedOrder sd Y
  rw [← dim] at member
  simpa only [map_mul,map_ofNat,mul_div_mul_left _ _ (two_ne_zero : (2:ℂ)≠0)] using member

theorem perron_quotient_mem (σ : ℂ ≃ₐ[ℚ] ℂ) :
    signedSquaredDimension sd / σ (fusionGlobalFPDim (C := C) ℂ:ℂ) ∈ signedOrder sd := by
  obtain ⟨χ,pos⟩ := exists_positive_grothendieck_character (C := C)
  let ψ := σ.toRingHom.comp (Complex.ofRealHom.comp χ)
  have f : codegree ψ=σ (fusionGlobalFPDim (C := C) ℂ:ℂ) := by
    rw [ModularDimension.globalFPDim_of_character χ pos]
    simp [ψ,codegree]
  obtain ⟨Y,dim⟩ := ordinary_codegree_quotient_dimension sd ψ (f.trans_ne
    ((map_ne_zero σ).mpr (by exact_mod_cast (fusionGlobalFPDim_pos (C := C)).ne')))
  rw [← f,dim]
  exact dimension_mem_signedOrder sd Y

/-- All cross-quotients belong to the same signed order, even if the
embeddings maximizing the two codegrees are different. -/
theorem conjugate_quotient_mem_signedOrder (σ τ : ℂ ≃ₐ[ℚ] ℂ) :
    σ (signedSquaredDimension sd) / τ (fusionGlobalFPDim (C := C) ℂ:ℂ) ∈ signedOrder sd := by
  let E := signedSquaredDimension sd
  have dn := signedSquaredDimension_isDNumber sd
  have inv : IsIntegral ℤ ((E/σ E)⁻¹) := by
    have r := ((isDNumber_iff_integral_ratios dn.choose).mp dn σ.symm).map σ.toRingHom.toIntAlgHom
    change IsIntegral ℤ (σ (E/σ.symm E)) at r
    simpa only [map_div₀,AlgEquiv.apply_symm_apply,inv_div] using r
  have nen : E≠0 := by
    have n := sphericalGlobalDimension_ne_zero (coverPivotal sd) (coverPivotal_spherical sd)
    rw [cover_dimension_eq_twice] at n
    exact right_ne_zero_of_mul n
  have m := (signedOrder sd).mul_mem (perron_quotient_mem sd τ)
    (inv_mem_of_integral_inv _ (signed_codegree_unit_mem sd σ) inv)
  change E/_*(E/σ E)⁻¹ ∈ _ at m
  simpa only [inv_div,div_mul_div_comm,mul_comm E,mul_div_mul_right _ _ nen] using m

/-- The unit column gives an integer on every element of the signed
order, since the Grothendieck ring has the signed lifts for its basis. -/
theorem unit_column_integer {ι : Type*} [Fintype ι] (τ : ι → (ℂ ≃ₐ[ℚ] ℂ))
    (col : ∀ j : SimpleClass C, ∑ i,τ i (positiveLiftDimension sd j/signedSquaredDimension sd)=
      if j=fusionUnitClass ℂ then 1 else 0) {x : ℂ} (hx : x ∈ signedOrder sd) :
    ∃ n : ℤ, ∑ i,τ i (x/signedSquaredDimension sd)=(n:ℂ) := by
  let p := coverPivotal sd
  let B := simpleBasis (C := Cover sd) ℂ
  let E := signedSquaredDimension sd
  have mark (j : SimpleClass (Cover sd)) :
      ∃ n : ℤ, ∑ i, τ i (pivotalCharacter p (B j)/E)=(n:ℂ) := by
    obtain ⟨⟨sign,j⟩,rfl⟩ := (simpleClasses sd).surjective j
    simp only [B,p,simpleBasis_apply,pivotalCharacter_of,dimension_signed_simple]
    cases sign
    · refine ⟨if j=fusionUnitClass ℂ then 1 else 0,?_⟩
      simpa [E] using col j
    · refine ⟨-(if j=fusionUnitClass ℂ then 1 else 0 : ℤ),?_⟩
      simpa only [E,ite_true,neg_div,map_neg,Finset.sum_neg_distrib,Int.cast_neg,apply_ite Int.cast,
        Int.cast_one,Int.cast_zero] using congrArg Neg.neg (col j)
  choose n hn using mark
  obtain ⟨y,rfl⟩ := hx
  refine ⟨∑ j,B.repr y j*n j,?_⟩
  change (∑ i,τ i (pivotalCharacter p y/E))=_
  conv_lhs => rw [← B.sum_repr y,map_sum,Finset.sum_div]
  simp only [map_sum,zsmul_eq_mul,mul_div_assoc,map_mul,map_intCast]
  rw [Finset.sum_comm]
  simp only [← Finset.mul_sum,hn,Int.cast_sum,Int.cast_mul]

/-- Pairwise trace inequality of Lemma 9.3 for the original signed
order. The two involutive pairs refer to the second embedding. -/
theorem signed_order_pairing (τ : Fin 4 → (ℂ ≃ₐ[ℚ] ℂ)) (γ : ℂ ≃ₐ[ℚ] ℂ)
    (p q : Fin 4 → ℝ) (pp : ∀ i, 0<p i) (qp : ∀ i, 0<q i)
    (col : ∀ j : SimpleClass C, ∑ i,τ i (positiveLiftDimension sd j/signedSquaredDimension sd)=
      if j=fusionUnitClass ℂ then 1 else 0)
    (ordinary : ∀ i, τ i (fusionGlobalFPDim (C := C) ℂ:ℂ)=((p i:ℂ))⁻¹)
    (signed : ∀ i, τ i (γ (signedSquaredDimension sd))=((q i:ℂ))⁻¹)
    (ordPair : ∀ i, τ i (τ 1 (fusionGlobalFPDim (C := C) ℂ:ℂ))=
      τ (![1,0,3,2] i) (fusionGlobalFPDim (C := C) ℂ:ℂ))
    (signPair : ∀ i, τ i (τ 1 (γ (signedSquaredDimension sd)))=
      τ (![1,0,3,2] i) (γ (signedSquaredDimension sd))) :
    1 ≤ (p 0*p 1)*(1/q 0+1/q 1)+(p 2*p 3)*(1/q 2+1/q 3) := by
  let D : ℂ := fusionGlobalFPDim (C := C) ℂ
  let E := signedSquaredDimension sd
  let x := (γ E/D) * (τ 1 (γ E)/τ 1 D)
  have mem : x ∈ signedOrder sd := (signedOrder sd).mul_mem
    (conjugate_quotient_mem_signedOrder sd γ (AlgEquiv.refl : ℂ ≃ₐ[ℚ] ℂ))
    (conjugate_quotient_mem_signedOrder sd (γ.trans (τ 1)) (τ 1))
  have ne : E≠0 := by
    have n := sphericalGlobalDimension_ne_zero (coverPivotal sd) (coverPivotal_spherical sd)
    rw [cover_dimension_eq_twice] at n
    exact right_ne_zero_of_mul n
  have product := (signedOrder sd).mul_mem mem (signed_codegree_unit_mem sd γ)
  obtain ⟨n,coefficient⟩ := unit_column_integer sd τ col product
  have cancel : x*(E/γ E)/E=x/γ E := by field_simp [ne,(map_ne_zero γ).mpr ne]
  change (∑ i,τ i (x*(E/γ E)/E))=(n:ℂ) at coefficient
  rw [cancel] at coefficient
  have each (i) : τ i (x/γ E)=((p i * p (![1,0,3,2] i) / q (![1,0,3,2] i):ℝ):ℂ) := by
    simp only [x,D,E,map_div₀,map_mul,Complex.ofReal_div,Complex.ofReal_mul]
    rw [ordPair i,signPair i]
    simp only [ordinary,signed]
    field_simp [show (q i:ℂ)≠0 by exact_mod_cast (qp i).ne']
  simp only [each,← Complex.ofReal_sum] at coefficient
  have eq : ∑ i,p i*p (![1,0,3,2] i)/q (![1,0,3,2] i)=(n:ℝ) := by exact_mod_cast coefficient
  have positive : 0<(n:ℝ) := eq ▸ Finset.sum_pos (fun i _ => div_pos (mul_pos (pp _) (pp _)) (qp _)) Finset.univ_nonempty
  have lower : (1:ℝ)≤n := by exact_mod_cast (show (1:ℤ)≤n by exact (show (0:ℤ)<n by exact_mod_cast positive))
  rw [← eq,Fin.sum_univ_four] at lower
  norm_num only [Matrix.cons_val] at lower
  convert lower using 1; ring

end CatLib.RankFour
