/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 06:29:12 +08:00
-/
module

public import CatLib.Classification.RankFive.QuarticWeights

/-!
# The congruence in the signed order of a quartic category

Project the signed Grothendieck ring on the dimension character and
its unique complementary character. Every conjugate of the mass ratio
occurs with the same integral complementary coordinate. If an element
has rational integral coordinates, their difference is divisible by the
complementary codegree, by the unit coefficient formula.

This is the order argument for (6.3) in S. Palcoux, *Grothendieck rings
of complex fusion categories, rank 5*.
-/

@[expose] public section
noncomputable section
namespace CatLib.RankFive
open CategoryTheory MonoidalCategory IntrinsicSphericalization FusionCenter
  CharacterProjector InducedUnit BalancedCover CentralInvolution SphericalCharacter
open scoped Classical CatLib.BalancedCover.Cover
attribute [local instance] Abelian.hasFiniteBiproducts centerRigid
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 820000
set_option synthInstance.maxSize 4096

variable {C : Type*} [Category* C] [FusionCategory ℂ C] [Fintype (SimpleClass C)]
local notation "R" => signedGrothendieckRing C
local notation "Q" => quotientMap (signClass C + 1)
local notation "B" => signedGrothendieckBasis C
local notation "f" => signedQuotientCodegree C
local notation "u" => (fusionUnitClass (C := C) ℂ)
local notation "G" => (ℂ ≃ₐ[ℚ] ℂ)
local notation "S" => coverPivotal_spherical C
local notation "e" => signedDimensionCharacter C

variable [Fintype (SimpleClass (Cover C))]
variable [Fintype (signedGrothendieckRing C →+* ℂ)]
attribute [local instance] dimensionField_finite dimensionField_isAbelianGalois
local notation "Γ" => (dimensionField C ≃ₐ[ℚ] dimensionField C)
local notation "σ" => dimensionFieldLift C
local notation "J" => characterPerm R
local notation "E" => f (e)
local notation "Y" => (fusionGlobalFPDim (C := C) ℂ : ℂ)
variable {γ : G}

namespace QuarticDeficit
variable (p : QuarticDeficit C γ)

/-- The complementary character pairs with the signed categorical dimension.
The other four terms of the unit column depend only on the dimension. -/
def order : CharacterOrder R := by
  let := Fintype.ofFinite Γ
  refine {
    value := e
    rational := p.ψ
    modulus := p.b
    positive := by have := p.signed_low; omega
    algebraic := signed_character_integral C _
    integer := fun x => integer_of_fixed_complex (signed_character_integral C _ x)
      (fun τ => DFunLike.congr_fun (p.fixed τ) x)
    weight := fun z => ∑ g : Γ, σ g z / f (J (σ g) (e))
    unit_column := ?_ }
  intro z
  refine ⟨(B).repr z u,?_⟩
  have col := signed_unit_column C p.full z
  rw [p.split_sum p.degree p.out, p.signed] at col
  exact col

local notation "d" => Complex.ofRealHom.comp (fusionFPCharacter (C := Cover C) ℂ)

theorem perron_at_fixed (τ : G) :
    p.ψ (signedInduction C (τ.toRingHom.comp (d))) = (p.r : ℂ) := by
  have rat (s : G) : s.toRingHom.comp (p.ψ.comp Q) = p.ψ.comp Q := by
    rw [← RingHom.comp_assoc,p.fixed]
  have eq : p.ψ (signedInduction C (τ.toRingHom.comp (d))) = p.ψ (signedInduction C (d)) :=
    rational_entry (S) (p.ψ.comp Q) rat (d) τ
  rw [eq]
  have val := inductionMass_eq C p.ψ
  change (p.profile.x p.ψ : ℂ) = _ at val
  have nb := signedQuotientCodegree_ne C p.ψ
  rw [p.ordinary,Complex.ofReal_inv,Complex.ofReal_natCast,eq_div_iff nb,
    p.signed,p.product,Nat.cast_mul,← mul_assoc] at val
  have na : (p.a : ℂ) ≠ 0 := by exact_mod_cast (show p.a ≠ 0 from by have := p.low; omega)
  rwa [inv_mul_cancel₀ na,one_mul,eq_comm] at val

theorem represents_ratio (g : Γ) : p.order.Represents p.r (p.ratio g) := by
  obtain ⟨w,hw⟩ := exists_conjugate_unit C (γ.trans (σ g))
  let V := signedInduction C ((σ g).toRingHom.comp (d))
  refine CharacterOrder.Represents.exact_pair (x := V * ↑(w⁻¹)) ?_ ?_
  · change (e) (V * ↑(w⁻¹)) = _
    apply mul_right_cancel₀ (w.isUnit.map (e)).ne_zero
    rw [← map_mul,mul_assoc,Units.inv_mul,mul_one,hw,p.ratio_formula,
      show V = signedInduction C ((σ g).toRingHom.comp (d)) from rfl,signedInduction_dimension,dualCodegree_comp,cover_fp_codegree,
      map_mul,map_ofNat,AlgEquiv.trans_apply]
    change 2 * (E) / (2 * σ g Y) = _
    rw [mul_div_mul_left _ _ (two_ne_zero : (2 : ℂ) ≠ 0)]
    have nz := (map_ne_zero_iff (σ g) (σ g).injective).mpr
      ((map_ne_zero_iff γ γ.injective).mpr (signedQuotientCodegree_ne C (e)))
    field_simp
  · change p.ψ (V * ↑(w⁻¹)) = ((p.r : ℤ) : ℂ)
    rw [Int.cast_natCast]
    apply mul_right_cancel₀ (w.isUnit.map p.ψ).ne_zero
    rw [← map_mul,mul_assoc,Units.inv_mul,mul_one,hw,p.signed,map_natCast,
      div_self (by rw [← p.signed]; exact signedQuotientCodegree_ne C p.ψ),mul_one]
    exact p.perron_at_fixed _

end QuarticDeficit
end CatLib.RankFive
