/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 06:31:39 +08:00
-/
module

public import CatLib.Classification.RankFive.Quadratic.RationalPartner
public import CatLib.FusionCategory.Center.LineCodegree
public import CatLib.FusionCategory.Center.SphericalCharacter

/-! # Values on the induced-unit constituents at an inert prime -/

@[expose] public section
noncomputable section
namespace CatLib.RankFive.Quadratic
open CategoryTheory MonoidalCategory GrothendieckRing CharacterProjector InducedUnit
open IntrinsicSphericalization QuadraticCharacter Codegree Frobenius.Tower.OrbitDegree
open scoped Classical ComplexConjugate
attribute [local instance] Abelian.hasFiniteBiproducts dimensionField_finite
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 750000

variable {C : Type*} [Category* C] [FusionCategory ℂ C] [Fintype (SimpleClass C)]
local notation "I" => SimpleClass C
local notation "o" => fusionUnitClass (C := C) ℂ
local notation "K" => dimensionField C
local notation "R" => (GrothendieckRing C →+* ℂ)
local notation "G" => (ℂ ≃ₐ[ℚ] ℂ)
local notation "d" => (Complex.ofRealHom.comp (fusionFPCharacter (C := C) ℂ))
local notation "D" => (fusionGlobalFPDim (C := C) ℂ)

open FusionCenter SphericalCharacter
attribute [local instance] centerRigid
set_option synthInstance.maxSize 4096

variable (p : PivotalStructure C) (hs : p.IsSpherical)
    (hp : ∀ i : SimpleClass C, pivotalDimension ℂ p i.rep = (fusionFPDim ℂ i.rep:ℂ))
local notation "X" => centralObject p hs

theorem line_symmetry (χ ψ : R) :
    χ (of (X ψ).1) * dualCodegree ψ = ψ (of (X χ).1) * dualCodegree χ :=
  (line p hs χ).reciprocity hs (line p hs ψ)

include hp in
theorem line_perron (χ : R) :
    d (of (X χ).1) = (D:ℂ) / dualCodegree χ := by
  rw [RingHom.comp_apply,fusionFPCharacter_of]
  change (fusionFPDim ℂ _ : ℂ) = _
  rw [← p.fpDim_of_simples hp]
  simpa only [centralObject,hp,fusionGlobalFPDim_eq_sum,Complex.ofReal_sum,Complex.ofReal_pow]
    using ((line p hs χ).dimension_and_transfer hs).1

variable {χ ψ ξ : GrothendieckRing C →+* ℂ}

include hp in
theorem line_three_perron (h : dualCodegree χ = 3) :
    χ (of (X d).1) = 1 := by
  have l := line_symmetry p hs χ d
  rw [line_perron p hs hp,h,fp_codegree] at l
  apply mul_right_cancel₀ (show (D:ℂ) ≠ 0 by
    rw [← fp_codegree]
    exact fun t => (dualCodegree_positive d).ne' (congrArg Complex.re t))
  linear_combination l

include hp in
theorem line_three_other (S : Frame C) (h : dualCodegree χ = 3) :
    χ (of (X S.other).1) = 1 := by
  have l := line_symmetry p hs χ S.other
  have v : S.other (of (X χ).1) = (S.P.lo:ℂ)/3 := by
    change S.τ (d (of (X χ).1)) = _
    rw [line_perron p hs hp,h,map_div₀,map_ofNat,S.bot]
  rw [v,h,S.other_codegree] at l
  apply mul_right_cancel₀ (show (S.P.lo:ℂ) ≠ 0 by exact_mod_cast S.P.lower_pos.ne')
  linear_combination l

section
variable [Fintype (GrothendieckRing C →+* ℂ)]

theorem line_sum (e : I ≃ R) (χ : R) :
    (∑ ρ : R, χ (of (X ρ).1)) = dualCodegree χ := by
  have h := full_unit_object e e.injective (X χ).1
  have w : Module.finrank ℂ ((o).rep ⟶ (X χ).1) = 1 := (line p hs χ).one
  rw [w,Nat.cast_one] at h
  rw [← Equiv.sum_comp e]
  conv_rhs => rw [← one_mul (dualCodegree χ),← h]
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun i _ => ?_
  have nz : dualCodegree (e i) ≠ 0 := fun t =>
    (dualCodegree_positive _).ne' (congrArg Complex.re t)
  rw [div_mul_eq_mul_div,eq_div_iff nz,line_symmetry]

namespace Frame
variable {S : Frame C} {M : Ideal (integralClosure ℤ ℂ)}

include hp in
theorem Triple.three_sum (T : S.Triple χ ψ ξ) (h : dualCodegree χ = 3) :
    χ (of (X χ).1) + χ (of (X ψ).1) + χ (of (X ξ).1) = 1 := by
  have l := line_sum p hs (rowEquiv S.rank) χ
  rw [T.full_sum,line_three_perron p hs hp h,line_three_other p hs hp S h,h] at l
  linear_combination l

private theorem split_congruence {g k : ℕ} {a b c y z : ℤ}
    (div : 9 ∣ 3+g) (coprime : ¬ 3 ∣ k) (sum : a+b+c = 1)
    (red : 3 ∣ a-y) (hy : b*g = y*3) (hz : c*k = z*3) : False := by
  have div9 : (9:ℤ) ∣ 3+(g:ℤ) := by exact_mod_cast div
  have t : 9 ∣ 3*b + y*3 := by
    rw [← hy,mul_comm _ b,← mul_add]
    exact dvd_mul_of_dvd_right div9 _
  have n : ¬ (3:ℤ) ∣ k := by exact_mod_cast coprime
  have w : 3 ∣ c := ((show Prime (3:ℤ) by norm_num).dvd_or_dvd
    (show 3 ∣ c * k by rw [hz]; exact dvd_mul_left _ _)).resolve_right n
  omega

include hs hp in
theorem Triple.no_rational_partner (T : S.Triple χ ψ ξ)
    (proj : S.P.gap^2 ≤ 1/S.c) (disc : S.c = 5 ∨ S.c = 8)
    (m : M.IsPrime) (u : M.under ℤ = Ideal.span {(3:ℤ)}) (r : SameReduction M χ ψ)
    (h : dualCodegree χ = 3) (iy : isIntegralRow ψ) (iz : isIntegralRow ξ)
    {g k : ℕ} (hy : dualCodegree ψ = g) (hz : dualCodegree ξ = k) : False := by

  obtain ⟨div,coprime⟩ := T.partner_bound proj disc m u r h iy iz hy hz
  have sum := T.three_sum p hs hp h
  have one := line_symmetry p hs χ ψ
  have two := line_symmetry p hs χ ξ
  have ix := S.three_integral h
  obtain ⟨a,ha⟩ := integral_eval ix (X χ).1
  obtain ⟨b,hb⟩ := integral_eval ix (X ψ).1
  obtain ⟨c,hc⟩ := integral_eval ix (X ξ).1
  obtain ⟨y,ey⟩ := integral_eval iy (X χ).1
  obtain ⟨z,ez⟩ := integral_eval iz (X χ).1
  rw [ha,hb,hc] at sum
  rw [hb,hy,ey,h] at one
  rw [hc,hz,ez,h] at two
  exact split_congruence (b:=b) (c:=c) (z:=z) div coprime (by exact_mod_cast sum)
    (r.dvd_sub (p:=3) u _ ha ey) (by exact_mod_cast one) (by exact_mod_cast two)

end Frame
end

namespace Frame
variable {S : Frame C} {M : Ideal (integralClosure ℤ ℂ)}

theorem equal_partner (S : Frame C) (h : dualCodegree χ = 3)
    {g : ℕ} (hy : dualCodegree ψ = g)
    (pair : ∃ σ : G, σ.toRingHom.comp ψ = ξ) :
    χ (of (X ψ).1) = χ (of (X ξ).1) := by
  obtain ⟨σ,hσ⟩ := pair
  have one := line_symmetry p hs χ ψ
  have two := line_symmetry p hs χ ξ
  have hz : dualCodegree ξ = g := by rw [← hσ,dualCodegree_comp,hy,map_natCast]
  obtain ⟨b,hb⟩ := integral_eval (S.three_integral h) (X ψ).1
  rw [hb,hy,h] at one
  apply_fun σ at one
  rw [map_mul,map_intCast,map_natCast,map_mul,map_ofNat,← hb] at one
  have e : σ (ψ (of (X χ).1)) = ξ (of (X χ).1) := DFunLike.congr_fun hσ _
  rw [e] at one
  rw [hz,h] at two
  have nz : (g:ℂ) ≠ 0 := by
    rw [← hy]
    exact fun t => (dualCodegree_positive ψ).ne' (congrArg Complex.re t)
  exact mul_right_cancel₀ nz (one.trans two.symm)

theorem avoid_zero_partner (h : dualCodegree χ = 3) (u : M.under ℤ = Ideal.span {(3:ℤ)})
    (r : SameReduction M χ ψ) (a : χ (of (X χ).1) = 1) (b : χ (of (X ψ).1) = 0) :
    False := by
  have e := line_symmetry p hs χ ψ
  rw [b,h,zero_mul] at e
  have z : ψ (of (X χ).1) = 0 := (mul_eq_zero.mp e.symm).resolve_right (by norm_num)
  have div := r.dvd_sub (p:=3) u (X χ).1 (x:=1) (y:=0) (by simpa using a) (by simpa using z)
  norm_num at div

end Frame

end CatLib.RankFive.Quadratic
