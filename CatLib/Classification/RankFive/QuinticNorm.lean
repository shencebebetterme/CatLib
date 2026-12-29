/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 05:51:48 +08:00
-/
module

public import CatLib.Classification.RankFive.SignedRank
public import CatLib.NumberTheory.FixedIntegers

/-! # Dyadic norm of the quintic Perron dimension

An integral character table which separates above two has odd
discriminant. Applied to the transitive signed orbit, the quintic
descent identifies that product with the ordinary dimension norm.
This uses no assumption of a positive pivotal structure.
-/

@[expose] public section
noncomputable section
namespace CatLib.RankFive
open Matrix NumberField
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 540000

theorem IntegralCharacterTable.odd_product
    {K : IntermediateField ℚ ℂ} [FiniteDimensional ℚ K] [IsGalois ℚ K]
    {A : Matrix (Fin 5) (Fin 5) ℂ} {M : Fin 5 → Fin 5 → Fin 5 → ℤ}
    (a : IntegralCharacterTable K A M) (sep : a.Separated) {n : ℕ}
    (product : (∏ i, ∑ j, A i j ^ 2) = (n : ℂ)) : Odd n := by
  obtain ⟨P,hP,two,σ,frob⟩ := exists_residue_frobenius K Nat.prime_two
  let F := 𝓞 K ⧸ P
  let q := Ideal.Quotient.mk P
  let : Field F := Ideal.Quotient.field P
  let : CharP F 2 := (CharP.charP_iff_prime_eq_zero Nat.prime_two).mpr
    (by rw [← map_natCast q]; exact Ideal.Quotient.eq_zero_iff_mem.mpr two)
  obtain ⟨one,mul,orth⟩ := a.reduce q
  have det := IsMultiplicativeRow.det_ne_zero mul one (sep q σ frob)
  let T := a.integerTable
  let φ := K.val.toRingHom.comp (algebraMap (𝓞 K) K)
  have val (i j) : φ (T i j) = A i j := rfl
  have id : (∏ i, ∑ j, T i j ^ 2) = (n : 𝓞 K) := by
    have inj : Function.Injective φ := K.val.injective.comp RingOfIntegers.coe_injective
    apply inj
    simp only [map_prod,map_sum,map_pow,val,map_natCast,product]
  have ne : (n : F) ≠ 0 := by
    rw [← map_natCast q,id.symm,map_prod]
    refine Finset.prod_ne_zero_iff.mpr fun i _ => ?_
    simp only [map_sum,map_pow]
    exact sum_sq_row_ne_zero _ det orth i
  exact Nat.not_even_iff_odd.mp (fun hn => ne ((CharP.cast_eq_zero_iff F 2 n).mpr hn.two_dvd))

end CatLib.RankFive

namespace CatLib.RankFive
open CatLib.IntrinsicSphericalization
open CategoryTheory MonoidalCategory FusionCenter CharacterProjector InducedUnit
open BalancedCover CentralInvolution
open scoped Classical CatLib.BalancedCover.Cover ComplexConjugate
attribute [local instance] Abelian.hasFiniteBiproducts centerRigid
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 780000

variable {C : Type*} [Category* C] [FusionCategory ℂ C] [Fintype (SimpleClass C)]
local notation "I" => SimpleClass C
local notation "D" => Cover C
local notation "R" => signedGrothendieckRing C
local notation "K" => (R →+* ℂ)
local notation "q" => quotientMap (signClass C + 1)
local notation "B" => signedGrothendieckBasis C
local notation "f" => signedQuotientCodegree C
local notation "u" => (fusionUnitClass (C := C) ℂ)
local notation "P" => coverPivotal C
local notation "G" => (ℂ ≃ₐ[ℚ] ℂ)

attribute [local instance] fusionCategory_center FusionCategory.center
open FusionCenter.Restriction SphericalCharacter
set_option synthInstance.maxSize 4096

variable [Fintype (SimpleClass (Cover C))]
local notation "S" => coverPivotal_spherical C
local notation "A" => centralClass (P) (S)
local notation "d" => Complex.ofRealHom.comp (fusionFPCharacter (C := Cover C) ℂ)
local notation "F" => fusionGlobalFPDim (C := C) ℂ
local notation "e" => signedDimensionCharacter C

variable [Fintype (signedGrothendieckRing C →+* ℂ)]
attribute [local instance] dimensionField_finite dimensionField_isAbelianGalois
local notation "J" => (characterPerm R)
local notation "E" => f (e)

omit [Fintype (SimpleClass (Cover C))] in
private theorem signed_product_nat :
    ∃ n : ℕ, ∏ χ : K, f χ = (n : ℂ) := by
  have integral : IsIntegral ℤ (∏ χ : K, f χ) :=
    IsIntegral.prod _ (fun χ _ => (signedQuotientCodegree_conditions C χ).2.choose)
  have fixed (σ : G) : σ (∏ χ : K, f χ) = ∏ χ : K, f χ := by
    rw [map_prod]
    simp_rw [signedQuotientCodegree_conjugate]
    exact Equiv.prod_comp (J σ) (f)
  obtain ⟨z,h⟩ := integer_of_fixed_complex integral fixed
  have pos : 0 < (z : ℝ) := by
    have r : (z : ℝ) = ∏ χ : K, (f χ).re := by
      apply Complex.ofReal_injective
      rw [Complex.ofReal_intCast,h,Complex.ofReal_prod]
      simp only [(signedQuotientCodegree_pos C _).2]
    rw [r]
    exact Finset.prod_pos fun χ _ => (signedQuotientCodegree_pos C χ).1
  have nz : 0 < z := by exact_mod_cast pos
  exact ⟨z.toNat,by rw [← h,← Int.cast_natCast,Int.toNat_of_nonneg nz.le]⟩

namespace SignedProfileData
variable {γ : G} (p : SignedProfileData C γ)
    (deg : Module.finrank ℚ (dimensionField C) = 5)
    (rank : Fintype.card (SimpleClass C) = 5)
include p deg rank

theorem signed_product_odd :
    ∃ n : ℕ, Odd n ∧ ∏ χ : K, f χ = (n : ℂ) := by
  obtain ⟨n,t⟩ := signed_product_nat (C := C)
  obtain ⟨l,_⟩ := p.profile.numbering (p.full.trans rank)
  let w := Fintype.equivFinOfCardEq rank
  let r := (Equiv.swap 0 (w u)).trans w.symm
  have r0 : r 0 = u := by simp [r]
  refine ⟨n,IntegralCharacterTable.odd_product _ (p.signed_orbit_separated l r deg r0) ?_,t⟩
  simp_rw [← p.signed_orbit_square l r deg]
  rw [l.prod_comp (f),t]

local notation "L" => dimensionField C
local notation "Y" => (L ≃ₐ[ℚ] L)
local notation "v" => (Subtype.mk ((F) : ℂ) (globalFPDim_mem_dimensionField (C := C)) : L)

theorem quintic_norm :
    (∏ ρ : Y, (ρ (v) : ℂ)) = ∏ χ : K, f χ := by
  obtain ⟨l,_⟩ := p.profile.numbering (p.full.trans rank)
  choose σ act using p.orbit_row l deg
  obtain ⟨τ,hτ⟩ := p.quintic_conjugate deg rank
  let κ : Fin 5 → Y := fun i => (σ i * τ⁻¹).restrictNormal (L)
  have row (i) : (κ i (v) : ℂ) = f (l i) := by
    refine (AlgEquiv.restrictNormal_commutes (σ i * τ⁻¹) (L) (v)).trans ?_
    change σ i (τ⁻¹ ((F) : ℂ)) = _
    rw [← hτ]
    rw [show τ⁻¹ (τ (E)) = E from τ.symm_apply_apply _,signedQuotientCodegree_conjugate,act]
  have inj : Function.Injective κ := by
    intro i j he
    apply l.injective
    rw [← act i,← act j]
    apply RingHom.ext
    intro z
    have mem : (e) z ∈ L := by
      rw [← (B).sum_repr z,map_sum]
      refine (L).sum_mem fun k _ => ?_
      rw [zsmul_eq_mul,map_mul,map_intCast,signedDimensionCharacter_apply]
      exact (L).mul_mem ((L).intCast_mem _) (IntermediateField.subset_adjoin ℚ
        (Set.range (simpleDimension C)) ⟨k,rfl⟩)
    let z' : L := ⟨τ ((e) z),aut_mem_of_normal (L) mem τ⟩
    have g (k) : (κ k z' : ℂ) = σ k ((e) z) := by
      refine (AlgEquiv.restrictNormal_commutes (σ k * τ⁻¹) (L) z').trans ?_
      change σ k (τ⁻¹ (τ ((e) z))) = _
      simp
    change σ i ((e) z) = σ j ((e) z)
    rw [← g,← g,he]
  have card : Fintype.card (Fin 5) = Fintype.card Y := by
    rw [Fintype.card_fin,← Nat.card_eq_fintype_card,IsGalois.card_aut_eq_finrank,deg]
  let κ' := Equiv.ofBijective κ ((Fintype.bijective_iff_injective_and_card κ).mpr ⟨inj,card⟩)
  rw [← l.prod_comp,← κ'.prod_comp]
  exact Finset.prod_congr rfl fun i _ => row i

end SignedProfileData

omit [Fintype (SimpleClass (Cover C))] [Fintype (signedGrothendieckRing C →+* ℂ)] in
/-- The norm of the global Frobenius–Perron dimension in the quintic
dimension field is a positive odd integer. -/
theorem quintic_perron_odd (rank : Fintype.card (SimpleClass C) = 5)
    (irr : ¬ IsWeaklyIntegralFusion (C := C) ℂ)
    (deg : Module.finrank ℚ (dimensionField C) = 5) :
    ∃ n : ℕ, Odd n ∧ (∏ ρ : dimensionField C ≃ₐ[ℚ] dimensionField C,
      (ρ ⟨((F) : ℂ),globalFPDim_mem_dimensionField (C := C)⟩ : ℂ)) = (n : ℂ) := by
  let := SimpleClass.fintype ℂ (D)
  let := Fintype.ofEquiv I (signedRowEquiv rank)
  obtain ⟨γ,p⟩ := exists_signed_profile rank irr
  rw [p.quintic_norm deg rank]
  exact p.signed_product_odd deg rank

end CatLib.RankFive
