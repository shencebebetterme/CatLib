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

/-- The pair of evaluations occurs in the signed integral order. -/
def represents (x : ℝ) (n : ℕ) : Prop :=
  ∃ z : R, (e) z = (x : ℂ) ∧ p.ψ z = (n : ℂ)

namespace represents
variable {p} {x y : ℝ} {m n : ℕ}

theorem add (h : p.represents x m) (k : p.represents y n) : p.represents (x + y) (m + n) := by
  obtain ⟨v,hv,gv⟩ := h
  obtain ⟨w,hw,gw⟩ := k
  exact ⟨v+w,by rw [map_add,hv,hw,Complex.ofReal_add],by rw [map_add,gv,gw,Nat.cast_add]⟩

theorem mul (h : p.represents x m) (k : p.represents y n) : p.represents (x * y) (m * n) := by
  obtain ⟨v,hv,gv⟩ := h
  obtain ⟨w,hw,gw⟩ := k
  exact ⟨v*w,by rw [map_mul,hv,hw,Complex.ofReal_mul],by rw [map_mul,gv,gw,Nat.cast_mul]⟩

theorem congruence (h : p.represents x m) (hx : x = (n : ℝ)) :
    n ≡ m [MOD p.b] := by
  let := Fintype.ofFinite Γ
  obtain ⟨z,hz,gz⟩ := h
  rw [hx,Complex.ofReal_natCast] at hz
  let w := z - n
  have eq (g : Γ) : J (σ g) (e) w / f (J (σ g) (e)) = 0 := by
    rw [characterPerm_apply,RingHom.comp_apply,show w = z - n from rfl,map_sub,hz,
      map_natCast,sub_self,map_zero,zero_div]
  have col := signed_unit_column C p.full w
  rw [p.split_sum p.degree p.out,Finset.sum_eq_zero (fun g _ => eq g),zero_add,
    p.signed, show w = z - n from rfl,map_sub,gz,map_natCast] at col
  have nb : (p.b : ℂ) ≠ 0 := by exact_mod_cast (show p.b ≠ 0 from by have := p.signed_low; omega)
  rw [div_eq_iff nb,mul_comm] at col
  apply Nat.modEq_iff_dvd.mpr
  refine ⟨(B).repr w u,?_⟩
  exact_mod_cast col

end represents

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

theorem represents_ratio (g : Γ) : p.represents (p.ratio g) p.r := by
  obtain ⟨w,hw⟩ := exists_conjugate_unit C (γ.trans (σ g))
  let V := signedInduction C ((σ g).toRingHom.comp (d))
  refine ⟨V * ↑(w⁻¹),?_,?_⟩
  · apply mul_right_cancel₀ (w.isUnit.map (e)).ne_zero
    rw [← map_mul,mul_assoc,Units.inv_mul,mul_one,hw,p.ratio_formula,
      show V = signedInduction C ((σ g).toRingHom.comp (d)) from rfl,signedInduction_dimension,dualCodegree_comp,cover_fp_codegree,
      map_mul,map_ofNat,AlgEquiv.trans_apply]
    change 2 * (E) / (2 * σ g Y) = _
    rw [mul_div_mul_left _ _ (two_ne_zero : (2 : ℂ) ≠ 0)]
    have nz := (map_ne_zero_iff (σ g) (σ g).injective).mpr
      ((map_ne_zero_iff γ γ.injective).mpr (signedQuotientCodegree_ne C (e)))
    field_simp
  · apply mul_right_cancel₀ (w.isUnit.map p.ψ).ne_zero
    rw [← map_mul,mul_assoc,Units.inv_mul,mul_one,hw,p.signed,map_natCast,
      div_self (by rw [← p.signed]; exact signedQuotientCodegree_ne C p.ψ),mul_one]
    exact p.perron_at_fixed _

end QuarticDeficit
end CatLib.RankFive
