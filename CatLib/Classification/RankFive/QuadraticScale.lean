/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 06:15:41 +08:00
-/
module

public import CatLib.Classification.RankFive.QuadraticDiscriminant

/-! # Integrality of the scaled complementary mass

For signed codegrees with first orbit constant, the first value is a
multiple of the rational codegree. If the second orbit has square norm,
scaling its mass by the square root clears denominators. The d-number
condition on the second orbit gives this directly, with no extra
divisibility assumption on its trace.

This treats the exceptional small traces in the quadratic step of
S. Palcoux, *Grothendieck rings of rank 5*, §6.2.
-/

@[expose] public section
noncomputable section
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
local notation "πq" => quotientMap (signClass C + 1)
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
local notation "d" => Complex.ofRealHom.comp (fusionFPCharacter (C := Cover C) ℂ)
local notation "F" => fusionGlobalFPDim (C := C) ℂ
local notation "e" => signedDimensionCharacter C

variable [Fintype (signedGrothendieckRing C →+* ℂ)]
attribute [local instance] dimensionField_finite dimensionField_isAbelianGalois
local notation "J" => (characterPerm R)

local notation "L" => dimensionField C
local notation "π₂" => (Equiv.swap 0 1 * Equiv.swap 2 3 : Equiv.Perm (Fin 5))
open QuadraticCharacter

namespace QuadraticRows
variable (r : QuadraticRows C)
local notation "m" => r.p.profile
local notation "ρ" => r.τ.toRingEquiv

theorem norm_le : r.codeg 2 * r.codeg 3 ≤ r.codeg 0 * r.codeg 1 := by
  have ratio := r.integral_product (div_pos (r.pos 0) (r.pos 2))
    (div_pos (r.pos 1) (r.pos 3))
    (by rw [Complex.ofReal_div]; exact (L).div_mem (r.codeg_mem 0) (r.codeg_mem 2))
    (by rw [Complex.ofReal_div]; exact r.codegree_dvd 2)
    (by rw [Complex.ofReal_div,map_div₀,r.codeg_action,r.codeg_action,Complex.ofReal_div]; rfl)
  rw [div_mul_div_comm,one_le_div (mul_pos (r.pos _) (r.pos _))] at ratio
  exact ratio

theorem rational {g : ℕ} (four : r.codeg 4 = (g:ℝ)) (same : r.codeg 0 = r.codeg 1) :
    ∃ n : ℕ, r.codeg 0 = (n:ℝ) ∧ g ∣ n := by
  have fix : ρ ((r.codeg 0:ℂ) / r.codeg 4) = (r.codeg 0:ℂ) / r.codeg 4 := by
    rw [map_div₀,show ρ (r.codeg 0:ℂ) = (r.codeg 1:ℂ) from r.codeg_action 0,
      show ρ (r.codeg 4:ℂ) = (r.codeg 4:ℂ) from r.codeg_action 4,same]
  obtain ⟨n,eq⟩ := quadratic_fixed_integer r.pair
    ((L).div_mem (r.codeg_mem 0) (r.codeg_mem 4)) (r.codegree_dvd 4) fix
  have val : (n:ℝ) = r.codeg 0 / r.codeg 4 := by exact_mod_cast eq
  have pos : (0:ℝ) < n := val.symm ▸ div_pos (r.pos 0) (r.pos 4)
  have nonneg : 0 ≤ n := by exact_mod_cast pos.le
  refine ⟨g*n.toNat,?_,dvd_mul_right _ _⟩
  rw [Nat.cast_mul,← Int.cast_natCast n.toNat,Int.toNat_of_nonneg nonneg,← four,val,
    mul_div_cancel₀ _ (r.pos _).ne']

/-- The square root of the absolute norm rescales a d-number to an
algebraic unit. Only integrality of the resulting mass is needed. -/
private theorem scale_integral {N : ℕ} (square : r.codeg 2 * r.codeg 3 = (N:ℝ)^2) :
    IsIntegral ℤ (((N:ℝ) * r.x 2 : ℝ) : ℂ) := by
  have unit : IsIntegral ℤ ((N:ℂ) / r.codeg 2) := by
    apply IsIntegral.of_pow (by decide : 0 < 2)
    have eq : (N:ℂ)^2 = (r.codeg 2:ℂ) * r.codeg 3 := by exact_mod_cast square.symm
    rw [div_pow,eq,sq,mul_div_mul_left _ _ (by exact_mod_cast (r.pos 2).ne')]
    have ratio := (isDNumber_iff_integral_ratios (r.dNumber 3).choose).mp (r.dNumber 3) r.τ
    rw [r.codeg_action] at ratio
    exact ratio
  rw [← r.a_div,Complex.ofReal_mul,Complex.ofReal_natCast,Complex.ofReal_div,
    ← mul_div_assoc,mul_comm (N:ℂ),mul_div_assoc]
  exact (r.aint _).mul unit

private theorem scaled_pair {N : ℕ} (square : r.codeg 2 * r.codeg 3 = (N:ℝ)^2) :
    ∃ k : ℕ, 2 ≤ k ∧ (N:ℝ) * (r.x 2 + r.x 3) = k := by
  have hp : (0:ℝ) < N := by
    have b : 0 < (N:ℝ)^2 := (mul_pos (r.pos 2) (r.pos 3)).trans_eq square
    nlinarith only [b,Nat.cast_nonneg (α:=ℝ) N]
  have mem : (((N:ℝ) * r.x 2 : ℝ) : ℂ) ∈ L := by
    rw [Complex.ofReal_mul,Complex.ofReal_natCast]
    exact (L).mul_mem ((L).natCast_mem _) (r.xmem _)
  have act : r.τ (((N:ℝ)*r.x 2 : ℝ) : ℂ) = (((N:ℝ)*r.x 3 : ℝ) : ℂ) := by
    push_cast
    rw [map_mul,map_natCast,r.xaction]
    rfl
  have int := r.scale_integral square
  have prod := r.integral_product (mul_pos hp (r.xpos _)) (mul_pos hp (r.xpos _)) mem int act
  obtain ⟨n,_,tr,_⟩ := quadratic_trace_norm_integers (L) r.pair mem int
  rw [show ρ (((N:ℝ)*r.x 2 : ℝ) : ℂ) = (((N:ℝ)*r.x 3 : ℝ) : ℂ) from act] at tr
  have real : (n:ℝ) = (N:ℝ)*r.x 2 + (N:ℝ)*r.x 3 := by exact_mod_cast tr
  have lower : (2:ℝ) ≤ n := by
    have nn : (0:ℝ) < n := by rw [real]; exact add_pos (mul_pos hp (r.xpos _)) (mul_pos hp (r.xpos _))
    nlinarith only [prod,nn,congrArg (fun t => t^2) real,
      sq_nonneg ((N:ℝ)*r.x 2 - (N:ℝ)*r.x 3)]
  have bound : 2 ≤ n := by exact_mod_cast lower
  refine ⟨n.toNat,by omega,?_⟩
  rw [mul_add,← real,← Int.cast_natCast,Int.toNat_of_nonneg (by omega)]

theorem scaled {g N : ℕ} (four : r.codeg 4 = (g:ℝ)) (same : r.codeg 0 = r.codeg 1)
    (square : r.codeg 2 * r.codeg 3 = (N:ℝ)^2) (dvd : g ∣ N) :
    ∃ k : ℕ, 2 ≤ k ∧ (N:ℝ) * (1 - 1/g - (r.a 1 + r.a 0)/r.codeg 0) = k := by
  obtain ⟨k,low,pair⟩ := r.scaled_pair square
  obtain ⟨a,ap,va⟩ := r.four_ratio
  obtain ⟨t,eq⟩ := dvd
  have extra : (N:ℝ) * (r.x 4 - 1/g) = ((t*(a-1):ℕ):ℝ) := by
    rw [eq,Nat.cast_mul,Nat.cast_mul,Nat.cast_sub ap,Nat.cast_one,← r.a_div,va,← four]
    field_simp [(r.pos 4).ne']
  have old : (r.a 1 + r.a 0) / r.codeg 0 = r.x 1 + r.x 0 := by
    rw [add_div,r.a_div,same,r.a_div]
  refine ⟨k+t*(a-1),by omega,?_⟩
  rw [Nat.cast_add,← pair,← extra,old]
  linear_combination -(N:ℝ)*r.xsum

end QuadraticRows
end CatLib.RankFive
