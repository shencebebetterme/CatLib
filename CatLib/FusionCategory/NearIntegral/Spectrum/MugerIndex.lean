/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-24 09:13:52 +08:00
-/
module

public import CatLib.FusionCategory.NearIntegral.Spectrum.MugerDivisor
public import CatLib.FusionCategory.NearIntegral.Squarefree

/-! # The index of a nondegenerate subcategory of ordinary lifts -/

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
local notation "S" => (r).sMatrix ℂ
local notation "P" => (∑ i : L, weight ρ i)
include W

local notation "K" => fun i : L => traceValue N m (A i) (B i)
local notation "F" => fusionMultiplicity ℂ z.rep z.rep z.rep
local notation "M" => m^2*N
include h

local notation "Z" => fun i j : L =>
  (fusionMultiplicity ℂ z.rep (SimpleClass.rep i) (SimpleClass.rep j) : ℤ)
local notation "Y" => fun i j l : L =>
  (fusionMultiplicity ℂ (SimpleClass.rep i) (SimpleClass.rep j) (SimpleClass.rep l) : ℤ)
local notation "dual" => fusionDualClass (C:=Center C) ℂ

open scoped ComplexConjugate
local notation "T" => twistScalar ℂ (r)
local notation "J" => fun i : L => 2*B i-m*A i
local notation "R" => (x-W.σ x)
local notation "Q" => (N*(m^2*N+4) : ℤ)
variable {U : ClosedSimpleClasses ℂ C} (mem : ∀ i, U.mem i ↔ i ≠ ρ)
local notation "V" => U.tensorPreimage (Center.forget C)
local notation "H" => (V).centralizer
local notation "VL" => {i : L // (V).mem i}
local notation "HL" => {i : L // (H).mem i}
variable (nd : IsMugerNondegenerate (U.tensorPreimage (Center.forget C)).Category)
include mem nd

omit mem nd W h [Fintype (SimpleClass C)] [Fintype (SimpleClass (Center C))] in
private theorem norm_divides {d c l δ : ℤ} {g w y v : ℂ}
    (dp : 0 < d) (lp : 0 < l) (iw : IsIntegral ℤ w) (iy : IsIntegral ℤ y)
    (norm : g * conj g = (l:ℂ)*w) (sqv : v^2 = (l:ℂ)*d*δ)
    (eq : (c:ℂ)*v = g*(d*y)) : d ∣ c^2*δ := by
  have dl : (d:ℂ) ≠ 0 := by exact_mod_cast dp.ne'
  have ll : (l:ℂ) ≠ 0 := by exact_mod_cast lp.ne'
  have q : ((c:ℂ)^2*δ)/d = g^2*y^2/l := by
    field_simp
    apply mul_left_cancel₀ dl
    linear_combination ((c:ℂ)*v+g*(d*y))*eq - (c:ℂ)^2*sqv
  have t := congrArg (starRingEnd ℂ) q
  simp only [map_div₀,map_mul,map_pow,map_intCast] at t
  apply dvd_cast dp.ne'
  rw [Int.cast_mul,Int.cast_pow]
  apply IsIntegral.of_pow (by decide : 0 < 2)
  rw [sq]
  have e : (g^2*y^2/l)*(conj g^2*conj y^2/l) = (w*(y*conj y))^2 := by
    field_simp
    linear_combination (y*conj y)^2*(g*conj g+l*w)*norm
  have prod := iy.mul (iy.map (starRingEnd ℂ).toIntAlgHom)
  have u₀ : IsIntegral ℤ ((w*(y*conj y))^2) := (iw.mul prod).pow 2
  rw [← e,← q,← t] at u₀
  exact u₀

omit mem nd W h [Fintype (SimpleClass C)] [Fintype (SimpleClass (Center C))] in
private theorem odd_index_one {d m nn : ℤ}
    (odd : Odd nn) (dn : d ∣ nn) (dm : d ∣ m^2)
    (dv : d ∣ (4-2*m)^2*(m^2*nn+4) ∨ d ∣ (-4-2*m)^2*(m^2*nn+4)) :
    d ∣ 1 := by
  have cp : IsCoprime nn 2 := by
    obtain ⟨k,e⟩ := odd
    exact ⟨1,-k,by linear_combination e⟩
  have co := (cp.of_isCoprime_of_dvd_left dn).pow_right («n»:=10)
  apply co.dvd_of_dvd_mul_right
  have t : d ∣ (16-4*m^2)^2*(m^2*nn+4) := by
    rcases dv with dv|dv
    · convert dv.mul_left ((4+2*m)^2) using 1
      ring
    · convert dv.mul_left ((-4+2*m)^2) using 1
      ring
  rw [show (16-4*m^2)^2*(m^2*nn+4) =
    m^2*((16-4*m^2)^2*nn+64*m^2-512) + 1*2^10 by ring] at t
  exact (dvd_add_right (dm.mul_right _)).mp t

theorem index_integral (sf : Squarefree (m^2*N+4)) (odd : Odd N) (le : 3*P ≤ N)
    {d : ℤ} (dp : 0 < d) (index : N = P*d) (dm : d ∣ m^2) :
    IsIntegral ℤ ((∑ i : HL, (J i.val : ℂ)^2 * T i.val ^ 2) / d) := by
  have dn : (d:ℂ) ≠ 0 := by exact_mod_cast dp.ne'
  rw [sum_div]
  apply IsIntegral.sum
  intro i _
  have dv : d ∣ J i.val ^ 2 := by
    rcases (ordinary_nonneg (ρ:=ρ) i.val).eq_or_lt with a|a
    · have q := W.pure_factor_index h mem nd sf odd le dp index i.val i.property a.symm
      change d ∣ (2*B i.val-m*A i.val)^2
      rw [← a,mul_zero,sub_zero,mul_pow]
      exact dvd_mul_of_dvd_right q _
    have e := dm.mul_right (A i.val ^ 2)
    change d ∣ (2*B i.val-m*A i.val)^2
    rcases W.extreme h sf i.val a with b|b|b
    · rw [b,mul_zero,zero_sub,neg_sq,mul_pow]
      exact e
    · rw [show 2*B i.val-m*A i.val = m*A i.val by linear_combination -2*b,mul_pow]
      exact e
    · rw [show 2*B i.val-m*A i.val = 0 by linear_combination b,zero_pow (by decide : (2:ℕ) ≠ 0)]
      exact dvd_zero _
  have it : IsIntegral ℤ (T i.val) := IsIntegral.of_pow (ribbonTwistLevel_pos (r))
    (by rw [(ribbonTwistLevel_dvd_iff (r) _).mp (dvd_refl _) i.val]; exact isIntegral_one)
  obtain ⟨k,e⟩ := dv
  rw [← Int.cast_pow,e,Int.cast_mul,mul_assoc,mul_div_cancel_left₀ _ dn]
  exact (isIntegral_intCast _).mul (it.pow 2)

theorem index_one (sf : Squarefree (m^2*N+4)) (odd : Odd N) (le : 3*P ≤ N)
    {d : ℤ} (dp : 0 < d) (index : N = P*d) (dm : d ∣ m^2) : d ∣ 1 := by
  have lp : 0 < P := pos_of_mul_pos_left (index ▸ h.mass_positive : 0 < P*d) dp.le
  obtain ⟨g,w,iw,norm,eq⟩ := W.centralizer_moment h mem nd
  have t := (W.twist_second h).2
  rw [h.ordinary_indicator p odd,mul_one] at t
  have sd : fusionDualClass ℂ ρ = ρ := h.basedRing.selfDual
  have e : ρ.rep ≅ (ρ.repᘁ : C) := eqToIso (congrArg SimpleClass.rep sd.symm) ≪≫
    @SimpleClass.repOfIso _ _ _ (ρ.repᘁ : C) (simple_rightDual ℂ ρ.rep)
  have sqv : R^2 = ((P:ℤ):ℂ)*d*((m^2*N+4:ℤ):ℂ) := by
    rw [W.radical_square,index,Int.cast_mul,Int.cast_mul]
  have dn : (d:ℂ) ≠ 0 := by exact_mod_cast dp.ne'
  have iy := W.index_integral h mem nd sf odd le dp index dm
  apply odd_index_one odd (show d ∣ N from ⟨P,index.trans (mul_comm _ _)⟩) dm
  rcases secondIndicator_selfDual p _ e with sign|sign
  · left
    apply norm_divides dp lp iw iy norm sqv
    rw [mul_div_cancel₀ _ dn,← eq,t,sign]
    push_cast
    ring
  right
  apply norm_divides dp lp iw iy norm sqv
  rw [mul_div_cancel₀ _ dn,← eq,t,sign]
  push_cast
  ring

theorem all_lift_mass (sf : Squarefree (m^2*N+4)) (odd : Odd N) : N = P := by
  have mass := (W.square_coefficient_iff h mem).mp (W.square_coefficient h mem (W.extreme h sf))
  have fp : (0:ℤ) < F := by exact_mod_cast W.positive h
  have lp : 0 < P :=
    pos_of_mul_pos_right (mass ▸ mul_pos h.mass_positive fp : 0 < m^2 * P) (sq_nonneg _)
  obtain ⟨i,a,occ⟩ := W.pure_occurs h
  have hi := (H).mul z z i (W.generates mem) (W.generates mem)
    (by dsimp only at occ; exact_mod_cast occ.ne')
  obtain ⟨d,index⟩ := (dvd_mul_right _ _).trans (W.pure_factor_divides h mem nd sf odd i hi a)
  have dp : 0 < d := pos_of_mul_pos_right (index ▸ h.mass_positive : 0 < P*d) lp.le
  have dm : d ∣ m^2 := by
    refine ⟨F,?_⟩
    apply mul_left_cancel₀ lp.ne'
    rw [← mul_assoc,← index,mass,mul_comm]
  by_cases big : 3 ≤ d
  · have le : 3*P ≤ N := by
      rw [index,mul_comm]
      exact mul_le_mul_of_nonneg_left big lp.le
    have one := W.index_one h mem nd sf odd le dp index dm
    have := Int.le_of_dvd (by norm_num) one
    omega
  have ne : d ≠ 2 := by
    intro e
    obtain ⟨k,t⟩ := odd
    rw [e] at index
    omega
  rw [index,show d = 1 by omega,mul_one]

end Column
end Spectrum
open Spectrum
variable {U : ClosedSimpleClasses ℂ C} (mem : ∀ i, U.mem i ↔ i ≠ ρ)
local notation "V" => U.tensorPreimage (Center.forget C)
include h mem

theorem central_lifts_of_nondegenerate (irr : ¬ IsWeaklyIntegralFusion (C:=C) ℂ)
    {m : ℤ} (km : (κ : ℤ) = m*N) (sf : Squarefree (m^2*N+4)) (odd : Odd N)
    (nd : IsMugerNondegenerate (V).Category) (i : I) (hi : i ≠ ρ) :
    ∃ Z : Center C, Nonempty (i.rep ≅ Z.1) := by
  obtain ⟨p,hs⟩ := h.spherical_and_pseudoUnitary_conjugate.1
  obtain ⟨z,⟨W⟩⟩ := exists_column h hs irr km
  exact h.central_lifts_of_dvd irr (dvd_of_eq (W.all_lift_mass h mem nd sf odd)) i hi

/-- At odd ordinary dimension with squarefree reduced discriminant, a failure
of commutativity forces a nontrivial Müger center among the ordinary lifts. -/
theorem commutative_of_nondegenerate_lifts (irr : ¬ IsWeaklyIntegralFusion (C:=C) ℂ)
    {m : ℤ} (km : (κ : ℤ) = m*N) (sf : Squarefree (m^2*N+4)) (odd : Odd N)
    (nd : IsMugerNondegenerate (V).Category) :
    IsMulCommutative (GrothendieckRing C) :=
  h.commutative_of_central_lifts (h.central_lifts_of_nondegenerate mem irr km sf odd nd)

end CatLib.IsNearIntegralAt
