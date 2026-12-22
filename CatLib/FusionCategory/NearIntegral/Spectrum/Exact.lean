/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-23 07:28:39 +08:00
-/
module

public import CatLib.FusionCategory.NearIntegral.Spectrum.Mass
public import CatLib.FusionCategory.NearIntegral.Spectrum.Candidates

/-! # The exact cubic moment with intermediate traces -/

@[expose] public section
noncomputable section
namespace CatLib.IsNearIntegralAt
open CategoryTheory Limits MonoidalCategory FusionCenter FusionCenter.Restriction
open GrothendieckRing Finset
open scoped Classical
attribute [local instance] Abelian.hasFiniteBiproducts centerRigid fusionCategory_center
set_option synthInstance.maxHeartbeats 125000
set_option maxHeartbeats 1600000
set_option synthInstance.maxSize 4096
open InducedUnit CharacterProjector SelfDualSphericalization
set_option backward.isDefEq.respectTransparency false
variable {C : Type*} [Category* C] [FusionCategory ℂ C] [Fintype (SimpleClass C)]
    {ρ : SimpleClass C} (h : IsNearIntegralAt ℂ ρ)
local notation "I" => SimpleClass C
local notation "L" => SimpleClass (Center C)
local notation "κ" => fusionMultiplicity ℂ ρ.rep ρ.rep ρ.rep
local notation "n" => (fun i : I => (fusionMultiplicity ℂ (SimpleClass.rep i) ρ.rep ρ.rep : ℤ))
local notation "N" => (∑ i ∈ univ.erase ρ, n i ^ 2 : ℤ)
variable (p : PivotalStructure C)
local notation "x" => pivotalDimension ℂ p ρ.rep

attribute [local instance] FusionCategory.center BraidedFusionCategory.ofExisting
variable [Fintype (SimpleClass (Center C))]

set_option quotPrecheck false
local notation "G" => (∑ i : I, pivotalDimension ℂ p i.rep ^ 2)


namespace Spectrum
open ModularDimension
variable {p} {m : ℤ} {z : SimpleClass (Center C)}
local notation "A" => fun j : SimpleClass (Center C) => ordinaryMass ρ (SimpleClass.rep j).1
local notation "B" => fun j : SimpleClass (Center C) => (coeff j ρ : ℤ)
local notation "D" => fun j : SimpleClass (Center C) => pivotalDimension ℂ p (SimpleClass.rep j).1
local notation "u" => fusionUnitClass (C:=Center C) ℂ

namespace Column
variable (W : Column ρ p m z)
local notation "r" => ribbonCenterOfSpherical ℂ p W.hs
local notation "E" => fun j : SimpleClass (Center C) => D z * W.σ (D j)
include W


omit W [Fintype (SimpleClass (Center C))] in
private theorem cubic_aux {d e nn g a k : ℂ} (nd : d ≠ 0) (ne : e ≠ 0)
    (eq : nn * (d+e) = g*a) (ev : e/d+d/e-2 = k) :
    nn^2*(e^3/d-e*d + (d^3/e-d*e)) = g^2*(a^2*k) := by
  rw [← ev,← mul_assoc,← mul_pow,← eq]
  field_simp
  ring

def traceValue (nn m a b : ℤ) : ℤ :=
  if a = 0 then 0 else nn*(m*a-2*b)^2 / (a^2 + nn*b*(m*a-b))

local notation "K" => fun i : L => traceValue N m (A i) (B i)

include h

theorem trace_eq (i : L) (hi : 0 < A i) :
    E i / D i + D i / E i - 2 = (K i : ℂ) ∧
    (K i)*(A i ^ 2 + N * B i * (m*A i-B i)) = N*(m*A i-2*B i)^2 := by
  let c := m*A i-B i
  let q := A i ^ 2 + N * B i * c
  have cp : 0 ≤ c := by
    obtain ⟨π,t⟩ := W.signed
    unfold c
    rw [(W.pair_of_pos h i _ (t i) hi).2]
    exact Int.natCast_nonneg _
  have qp : 0 < q := add_pos_of_pos_of_nonneg (sq_pos_of_pos hi)
    (mul_nonneg (mul_nonneg h.mass_positive.le (Int.natCast_nonneg _)) cp)
  have x2 : x^2 = N * D z := by
    rw [W.dim,h.pivotal_quadratic,show (κ : ℂ) = m*(N : ℂ) by exact_mod_cast W.k]
    ring
  have pair : D i * E i = D z * (q : ℂ) := by
    rw [W.decomp_move h i,show D i = _ from decomp h p i]
    unfold q c
    rw [W.dim] at x2 ⊢
    simp only [Int.cast_add,Int.cast_mul,Int.cast_pow,Int.cast_sub]
    linear_combination (B i : ℂ)*((m : ℂ)*A i-B i)*x2
  have diff : (E i - D i)^2 = D z * ((N*(m*A i-2*B i)^2 : ℤ) : ℂ) := by
    rw [W.decomp_move h i,show D i = _ from decomp h p i]
    simp only [Int.cast_mul,Int.cast_pow,Int.cast_sub,Int.cast_ofNat]
    linear_combination ((m : ℂ)*A i-2*B i)^2*x2
  have nq : (q : ℂ) ≠ 0 := by exact_mod_cast qp.ne'
  obtain ⟨nd,ne⟩ := mul_ne_zero_iff.mp (pair.trans_ne (mul_ne_zero (W.nz z) nq))
  have zne := W.nz z
  have sne := (map_ne_zero W.σ).mpr nd
  have v : E i / D i + D i / E i - 2 = ((N*(m*A i-2*B i)^2 : ℤ) : ℂ) / q := by
    calc
      _ = (E i - D i)^2 / (D i * E i) := by field_simp; ring
      _ = _ := by rw [diff,pair]; exact mul_div_mul_left _ _ (W.nz z)
  have dv : q ∣ N*(m*A i-2*B i)^2 := by
    apply dvd_cast qp.ne'
    rw [← v]
    exact ((W.integral i).add (W.integral_inv h i)).sub
      (by exact_mod_cast (show IsIntegral ℤ ((2:ℤ):ℂ) from isIntegral_intCast _))
  have eq : K i * q = N*(m*A i-2*B i)^2 := by
    dsimp only [traceValue]
    rw [ite_eq_right hi.ne']
    exact Int.ediv_mul_cancel dv
  refine ⟨?_,eq⟩
  rw [v,← eq,Int.cast_mul,mul_div_cancel_right₀ _ nq]

omit [Fintype (SimpleClass (Center C))] in
theorem dimension_sum (i : L) : (N : ℂ)*(D i+E i) = G*(A i : ℂ) := by
  rw [W.decomp_move h i,show D i = _ from decomp h p i,
    h.pivotal_global,h.pivotal_quadratic,show (κ : ℂ) = m*(N : ℂ) by exact_mod_cast W.k]
  simp only [Int.cast_sub,Int.cast_mul]
  ring

theorem cubic_term (i : L) :
    (N : ℂ)^2*(E i^3/D i-E i*D i + (D i^3/E i-D i*E i)) =
      G^2*((A i : ℂ)^2*(K i : ℂ)) := by
  have nd := W.nz i
  have ne : E i ≠ 0 := mul_ne_zero (W.nz z) ((map_ne_zero W.σ).mpr nd)
  rcases (ordinary_nonneg (ρ:=ρ) i).eq_or_lt with a|a
  · have e : E i = -D i := by
      rw [W.decomp_move h i,show D i = _ from decomp h p i,← a]
      simp
    rw [e,← a]
    simp only [Int.cast_zero,zero_pow (by decide : (2:ℕ) ≠ 0),zero_mul,mul_zero]
    field_simp
    ring
  exact cubic_aux nd ne (W.dimension_sum h i) (W.trace_eq h i a).1

/-- Every intermediate trace contributes its full squared ordinary mass.
Pure exceptional objects have zero weight. -/
theorem exact_moment :
    2*N^2*(fusionMultiplicity ℂ z.rep z.rep (fusionDualClass ℂ z).rep : ℤ) =
      ∑ i : L, (A i)^2 * K i := by
  let f := fusionMultiplicity ℂ z.rep z.rep (fusionDualClass ℂ z).rep
  have rev : G^2*(f : ℂ) = ∑ i : L, (D i^3/E i-D i*E i) := by
    have e := congrArg W.σ W.moment
    rw [map_mul,map_pow,map_natCast] at e
    conv_rhs at e => rw [map_sum]
    have gg : G = D z * W.σ G := by
      rw [W.quotient,div_mul_cancel₀ _ ((map_ne_zero W.σ).mpr (sphericalGlobalDimension_ne_zero p W.hs))]
    rw [gg,mul_pow,mul_assoc,e,mul_sum]
    apply sum_congr rfl
    intro i _
    have nz := W.nz z
    have ne := (map_ne_zero W.σ).mpr (W.nz i)
    dsimp only
    simp only [map_sub,map_div₀,map_pow,map_mul,W.inverse,W.twice h]
    field_simp
  have t := sum_congr (rfl : (univ : Finset L) = univ) fun i _ => W.cubic_term h i
  rw [← mul_sum,sum_add_distrib,← W.moment,← rev,← mul_sum] at t
  have eu : 2*(N : ℂ)^2*(f : ℂ) = ∑ i : L, (A i : ℂ)^2*(K i : ℂ) := by
    apply mul_left_cancel₀ (pow_ne_zero 2 (sphericalGlobalDimension_ne_zero p W.hs))
    linear_combination t
  exact_mod_cast eu

end Column
end Spectrum
end CatLib.IsNearIntegralAt
