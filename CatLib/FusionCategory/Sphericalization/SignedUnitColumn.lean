/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 05:28:28 +08:00
-/
module

public import CatLib.FusionCategory.Sphericalization.SignedDimensionCharacter
public import CatLib.FusionCategory.Sphericalization.SignPowerMoments
public import CatLib.FusionCategory.Codegree.CharacterBound

/-! # Character inversion for the signed quotient

Orthogonality is inherited from the full cover by pairing the two lifts
of each simple. For a complete family of signed characters this recovers
the integer coefficient of the unit, including for products of arbitrary
columns. The entries of a character need not be real.
-/

@[expose] public section
noncomputable section
namespace CatLib.IntrinsicSphericalization
open CategoryTheory MonoidalCategory FusionCenter CharacterProjector InducedUnit
open BalancedCover CentralInvolution
open scoped Classical CatLib.BalancedCover.Cover ComplexConjugate
attribute [local instance] Abelian.hasFiniteBiproducts centerRigid
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 780000

variable (C : Type*) [Category* C] [FusionCategory ℂ C] [Fintype (SimpleClass C)]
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

theorem signedQuotientCodegree_pos (χ : K) :
    0 < (f χ).re ∧ ((f χ).re : ℂ) = f χ := by
  obtain ⟨_,h⟩ := (signedQuotientCodegree_conditions C χ).1
  obtain ⟨r,p,e⟩ := h (algebraicClosure ℚ ℂ).val
  change f χ = (r : ℂ) at e
  rw [e,Complex.ofReal_re]
  exact ⟨p,rfl⟩

theorem signedQuotientCodegree_ne (χ : K) : f χ ≠ 0 := by
  intro h
  have e := (signedQuotientCodegree_pos C χ).1
  rw [h,Complex.zero_re] at e
  exact lt_irrefl _ e

theorem signedQuotientCodegree_conjugate (σ : G) (χ : K) :
    σ (f χ) = f (σ.toRingHom.comp χ) := by
  simp only [signedQuotientCodegree,map_sum,map_mul]
  rfl

theorem signed_pullback_injective :
    Function.Injective (fun χ : K => χ.comp q) := by
  intro χ ψ e
  apply RingHom.ext
  intro z
  obtain ⟨x,rfl⟩ := (TwoSidedIdeal.span ({signClass C + 1} :
    Set (GrothendieckRing (D)))).ringCon.mk'_surjective z
  exact DFunLike.congr_fun e x

theorem signed_basis_unit : (B) u = 1 := by
  rw [signedGrothendieckBasis_apply,GrothendieckRing.of_iso (positiveLiftUnitIso C)]
  simp

/-- Orthogonality of distinct signed rows in the integral basis. -/
theorem signed_cross_character (χ ψ : K) (ne : χ ≠ ψ) :
    ∑ i : I, χ ((B) i) * ψ ((B) (fusionDualClass ℂ i)) = 0 := by
  let := Fintype.ofEquiv (Bool × SimpleClass C) (simpleClasses C)
  have e := Codegree.cross_character (χ.comp q) (ψ.comp q)
  rw [ite_eq_right ((signed_pullback_injective C).ne ne)] at e
  simp_rw [← character_dual_eq_conjugate] at e
  let l := simpleClasses C
  have t (b : Bool) (i : I) :
      χ (q (GrothendieckRing.of (l (b,i)).rep)) *
        ψ (q (GrothendieckRing.of ((l (b,i)).repᘁ : D))) =
        χ ((B) i) * ψ ((B) (fusionDualClass ℂ i)) := by
    let g := (dualIso (signedObjectIso C b i)).symm ≪≫ (signedObjectDual C b i).symm
    rw [GrothendieckRing.of_iso (signedObjectIso C b i),GrothendieckRing.of_iso g]
    cases b <;> simp [signedObject,signedGrothendieckBasis_apply,signedQuotient_opposite]
  rw [← l.sum_comp,Fintype.sum_prod_type,Fintype.sum_bool] at e
  simp only [RingHom.comp_apply,t,← two_mul] at e
  exact (mul_eq_zero.mp e).resolve_left (two_ne_zero)


section Complete
variable [Fintype (signedGrothendieckRing C →+* ℂ)]
    (full : Fintype.card (signedGrothendieckRing C →+* ℂ) = Fintype.card (SimpleClass C))
include full

/-- The integral functional on the signed order in character coordinates. -/
theorem signed_unit_column (z : R) :
    ∑ χ : K, χ z / f χ = (((B).repr z u : ℤ) : ℂ) := by
  let p : K ≃ I := Fintype.equivOfCardEq full
  let A : Matrix K K ℂ := Matrix.of fun χ i => χ ((B) (p i))
  let T : Matrix K K ℂ := Matrix.of fun χ i => χ ((B) (fusionDualClass ℂ (p i)))
  let v (i : K) : ℂ := (B).repr z (p i)
  have one (χ : K) : T χ (p.symm u) = 1 := by
    simp [T,fusionDualClass_unit,signed_basis_unit]
  have orth (χ ψ : K) (ne : χ ≠ ψ) : ∑ i, A χ i * T ψ i = 0 := by
    have eq := signed_cross_character C χ ψ ne
    rw [← p.sum_comp] at eq
    exact eq
  have norm (χ : K) : f χ = ∑ i, A χ i * T χ i := by
    rw [signedQuotientCodegree,← p.sum_comp]
    rfl
  have val (χ : K) : χ z = ∑ i, A χ i * v i := by
    conv_lhs => rw [← (B).sum_repr z]
    rw [map_sum,← p.sum_comp]
    apply Finset.sum_congr rfl
    intro i _
    rw [zsmul_eq_mul,map_mul,map_intCast,mul_comm]
    rfl
  simp_rw [val]
  rw [weighted_biorthogonal_row_sum A T (p.symm u) one orth _ norm (signedQuotientCodegree_ne C) v]
  simp [v]

theorem signed_inverse_sum : ∑ χ : K, (f χ)⁻¹ = 1 := by
  have h := signed_unit_column C full ((B) u)
  simpa only [signed_basis_unit,map_one,one_div] using
    (show ∑ χ : K, χ ((B) u) / f χ = 1 by rw [h]; simp)

end Complete

variable [Fintype (SimpleClass (Cover C))]

/-- The coefficient at a simple class in the signed order is the difference
between the two lift multiplicities. -/
theorem signed_repr_obj (Y : D) (i : I) :
    (B).repr (q (GrothendieckRing.of Y)) i =
      (Module.finrank ℂ ((simpleClasses C (false,i)).rep ⟶ Y) : ℤ) -
        Module.finrank ℂ ((simpleClasses C (true,i)).rep ⟶ Y) := by
  let l := simpleClasses C
  have pos (j : I) : q (GrothendieckRing.of (l (false,j)).rep) = (B) j := by
    rw [GrothendieckRing.of_iso (signedObjectIso C false j),signedGrothendieckBasis_apply]
    rfl
  have neg (j : I) : q (GrothendieckRing.of (l (true,j)).rep) = -(B) j := by
    rw [GrothendieckRing.of_iso (signedObjectIso C true j),signedGrothendieckBasis_apply]
    exact signedQuotient_opposite C (positive C j)
  rw [GrothendieckRing.of_eq_sum_simples ℂ,← l.sum_comp,Fintype.sum_prod_type,Fintype.sum_bool]
  simp only [map_add,map_sum,map_zsmul,pos,neg,map_neg,Module.Basis.repr_self,
    Finsupp.add_apply,Finsupp.finsetSum_apply,Finsupp.smul_apply,Finsupp.neg_apply]
  simp [l,Finsupp.single_apply,sub_eq_neg_add]

end CatLib.IntrinsicSphericalization
