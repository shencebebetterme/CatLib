/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-24 04:56:09 +08:00
-/
module

public import CatLib.FusionCategory.NearIntegral.Spectrum.TwistMoment
public import CatLib.FusionCategory.Center.CongruenceTheorem
public import CatLib.FusionCategory.Center.CyclotomicDiagonals
public import CatLib.Modular.QuadraticMoment

/-! # The conductor bounds on the exceptional multiplicity and second indicator -/

@[expose] public section
noncomputable section
namespace CatLib.IsNearIntegralAt
open CategoryTheory Limits MonoidalCategory FusionCenter FusionCenter.Restriction
open GrothendieckRing Finset
open scoped Classical
attribute [local instance] Abelian.hasFiniteBiproducts centerRigid fusionCategory_center
set_option synthInstance.maxHeartbeats 125000
set_option maxHeartbeats 1200000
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
local notation "T" => twistScalar ℂ (r)
local notation "J" => fun i : L => 2*B i-m*A i
local notation "R" => (x-W.σ x)
local notation "Q" => (N*(m^2*N+4) : ℤ)
open QuadraticCharacter IntermediateField
open scoped IntermediateField

include W h

omit h [Fintype (SimpleClass (Center C))] in
theorem radical_square : R^2 = (Q : ℂ) := by
  simp only [Int.cast_mul,Int.cast_add,Int.cast_pow,Int.cast_ofNat]
  rw [show R^2 = (x+W.σ x)^2-4*(x*W.σ x) by ring,W.swap,W.prod]
  ring

omit [Fintype (SimpleClass (Center C))] in
theorem radical_row (i : L) :
    (centerNormalizedS p (r) (u) i - centerNormalizedS p (r) z i) * R = (J i : ℂ) := by
  change (S (u) i/G - S z i/G) * R = _
  rw [sMatrix_vacuum,ribbonTrace_id_eq_ribbonSimpleDimension,W.dim_eq,W.row,
    ← sub_div,div_mul_eq_mul_div]
  apply (div_eq_iff (sphericalGlobalDimension_ne_zero p W.hs)).mpr
  have root : x * R = G := by
    rw [mul_sub,W.prod,h.pivotal_global]; ring
  rw [← root,show D z * W.σ (D i) = _ from W.decomp_move h i,show D i = _ from decomp h p i]
  push_cast
  ring

private theorem radical_field :
    let l := ribbonTwistLevel (r)
    letI : NeZero l := ⟨(ribbonTwistLevel_pos (r)).ne'⟩
    R ∈ ℚ⟮ZMod.stdAddChar (1:ZMod l)⟯ := by
  intro l
  let : NeZero l := ⟨(ribbonTwistLevel_pos (r)).ne'⟩
  let K := ℚ⟮ZMod.stdAddChar (1:ZMod l)⟯
  have tm (i : L) : T i ∈ K := by
    obtain ⟨a,_,e⟩ := (stdAddChar_one_primitive l).eq_pow_of_pow_eq_one
      ((ribbonTwistLevel_dvd_iff (r) l).mp (dvd_refl _) i)
    rw [← e]
    exact K.pow_mem (mem_adjoin_simple_self ℚ _) a
  have hv : ∑ i : L, T i * (J i : ℂ)^2 ∈ K :=
    K.sum_mem fun i _ => K.mul_mem (tm i) (K.pow_mem (K.intCast_mem (J i)) 2)
  rw [(W.twist_first h).2] at hv
  have mp : (m:ℂ) ≠ 0 := by exact_mod_cast W.mp.ne'
  have nz : -2*(m:ℂ) ≠ 0 := mul_ne_zero (by norm_num) mp
  simpa only [mul_div_cancel_left₀ _ nz] using
    K.div_mem hv (K.mul_mem (K.neg_mem (show (2:ℂ) ∈ K by simp)) (K.intCast_mem m))

omit h [Fintype (SimpleClass (Center C))] in
theorem radical_flip : W.σ R = -R := by
  have t := congrArg W.σ W.swap
  simp only [map_add,map_mul,map_intCast] at t
  rw [map_sub]
  linear_combination W.swap - t

/-- A single diagonal type controls every integral contrast with the
same denominator as the exceptional column. -/
theorem radical_character {d : ℕ} {s : ℤ} (sf : Squarefree d) (sq : Q = d*s^2) :
    let l := ribbonTwistLevel (r)
    letI : NeZero l := ⟨(ribbonTwistLevel_pos (r)).ne'⟩
    let M := centerCongruenceMatrices p W.hs (r) (centerBraidingTwist_induced p)
    ∃ χ : DirichletCharacter ℂ l, χ.IsQuadratic ∧ χ.Even ∧
      fundamentalDiscriminant d ∣ χ.conductor ∧
      ∀ i j : L, T i = 1 → T j = 1 → ∀ f : L → ℤ,
      (∀ k, (centerNormalizedS p (r) i k - centerNormalizedS p (r) j k) * R = f k) →
        CongruenceProjection.UpperType M.action χ 1
          (CongruenceProjection.basisVector i - CongruenceProjection.basisVector j) := by
  intro l
  let : NeZero l := ⟨(ribbonTwistLevel_pos (r)).ne'⟩
  let M := centerCongruenceMatrices p W.hs (r) (centerBraidingTwist_induced p)
  obtain ⟨γ,power,diag⟩ := centerCyclotomicDiagonals p W.hs (r) (centerBraidingTwist_induced p) M
  have disc : R^2 = (d:ℂ)*(s:ℂ)^2 := by rw [W.radical_square,sq]; push_cast; rfl
  have nz : R ≠ 0 := sub_ne_zero.mpr W.ne.symm
  obtain ⟨χ,quad,even,dvd,act⟩ := radical_conductor sf disc nz (W.radical_field h)
    W.σ W.radical_flip γ power
  refine ⟨χ,quad,even,dvd,fun i j hi hj f row => ?_⟩
  exact M.radical_type χ nz γ act diag (by simpa only [inv_eq_one] using hi)
    (by simpa only [inv_eq_one] using hj) f row

theorem conductor_estimates {d : ℕ} {s : ℤ} (sf : Squarefree d) (sq : Q = d*s^2) :
    let H := ∑ j ∈ univ.erase ρ, (n j : ℂ) * secondIndicator p j.rep
    (∀ (a k : ℕ), a ∣ fundamentalDiscriminant d → Nat.Coprime a k →
      ∀ t : Finset L, (∀ i ∈ t, T i ^ k = 1) → (∑ i ∈ t, J i ^ 2)*(a:ℤ) ≤ 2*Q) ∧
    m^2*(fundamentalDiscriminant d:ℤ) ≤ Q ∧
    ∀ a : ℕ, Odd a → a ∣ d →
      ‖2*secondIndicator p ρ.rep - m*H‖^2 * a ≤ (Q:ℝ) := by
  intro H
  let l := ribbonTwistLevel (r)
  let : NeZero l := ⟨(ribbonTwistLevel_pos (r)).ne'⟩
  let M := centerCongruenceMatrices p W.hs (r) (centerBraidingTwist_induced p)
  obtain ⟨γ,power,diag⟩ := centerCyclotomicDiagonals p W.hs (r) (centerBraidingTwist_induced p) M
  have fix (i : L) (a : vacuum i = 1) : (T i)⁻¹ = 1 := by
    simpa only [inv_eq_one,a,Nat.cast_one,mul_one] using
      twist_fixed p (r) (centerBraidingTwist_induced p) i
  have ne : (u) ≠ z := fun e => W.nontrivial (e ▸ unit (p:=p) (C:=C))
  have disc : R^2 = (d:ℂ)*(s:ℂ)^2 := by rw [W.radical_square,sq]; push_cast; rfl
  have nz : R ≠ 0 := sub_ne_zero.mpr W.ne.symm
  have bound := M.radical_estimates sf disc nz W.σ W.radical_flip (W.radical_field h) γ power diag ne
    (fix _ vacuum_unit) (fix _ W.vacuum_one) (J) (W.radical_row h)
  simp only [inv_inv,pow_one,(W.twist_first h).2,(W.twist_second h).2] at bound
  have np := h.mass_positive
  have qp : 0 < Q := by positivity
  have norm : ‖R‖^2 = (Q:ℝ) := by
    rw [← norm_pow,W.radical_square,Complex.norm_intCast,abs_of_pos (by exact_mod_cast qp)]
  have norm' : 0 < ‖R‖^2 := sq_pos_of_pos (norm_pos_iff.mpr nz)
  refine ⟨fun a k dvd co t ht => ?_,?_,?_⟩
  · have b := bound.1 a k dvd co t fun i hi => by rw [inv_pow,ht i hi,inv_one]
    rw [norm] at b
    exact_mod_cast b
  · have b := bound.2.1
    rw [norm_mul,mul_pow,norm_mul,mul_pow,norm_neg,Complex.norm_ofNat,Complex.norm_intCast,
      sq_abs,show ‖R‖^4 = ‖R‖^2*‖R‖^2 by ring] at b
    have z1 : (m:ℝ)^2 * (fundamentalDiscriminant d:ℝ) ≤ ‖R‖^2 := by
      apply le_of_mul_le_mul_left _ norm'
      linarith
    rw [norm] at z1
    exact_mod_cast z1
  intro a odd dvd
  have b := bound.2.2 a odd dvd
  change ‖(4*secondIndicator p ρ.rep - 2*m*H)*R‖^2 * a ≤ _ at b
  rw [show 4*secondIndicator p ρ.rep - 2*m*H = 2*(2*secondIndicator p ρ.rep-m*H) by ring,
    norm_mul,mul_pow,norm_mul,mul_pow,Complex.norm_ofNat,show ‖R‖^4 = ‖R‖^2*‖R‖^2 by ring] at b
  rw [← norm]
  apply le_of_mul_le_mul_left _ norm'
  linarith

theorem conductor_bounds {d : ℕ} {s : ℤ} (sf : Squarefree d) (sq : Q = d*s^2) :
    let H := ∑ j ∈ univ.erase ρ, (n j : ℂ) * secondIndicator p j.rep
    m^2*(fundamentalDiscriminant d:ℤ) ≤ Q ∧
    ∀ a : ℕ, Odd a → a ∣ d →
      ‖2*secondIndicator p ρ.rep - m*H‖^2 * a ≤ (Q:ℝ) := by
  exact (W.conductor_estimates h sf sq).2

/-- The two exceptional rows already use up the entire allowance when
the multiplier bound is sharp. Every other label with twist order
prime to the fundamental discriminant then has equal multiplicities. -/
theorem balanced_of_coprime_twist {d : ℕ} {s : ℤ} (sf : Squarefree d)
    (sq : Q = d*s^2) (sharp : m^2*(fundamentalDiscriminant d:ℤ) = Q)
    {i : L} (iu : i ≠ u) (iz : i ≠ z) {k : ℕ}
    (co : Nat.Coprime (fundamentalDiscriminant d) k) (fix : T i ^ k = 1) :
    2*B i = m*A i := by
  have ne : (u) ≠ z := fun e => W.nontrivial (e ▸ unit (p:=p) (C:=C))
  have tw (j : L) (a : vacuum j = 1) : T j = 1 := by
    simpa only [a,Nat.cast_one,mul_one] using
      twist_fixed p (r) (centerBraidingTwist_induced p) j
  have b := (W.conductor_estimates h sf sq).1 _ _ (dvd_refl _) co {i,u,z} (by
    intro j hj
    simp only [mem_insert,mem_singleton] at hj
    rcases hj with rfl|rfl|rfl
    · exact fix
    · rw [tw _ vacuum_unit,one_pow]
    · rw [tw _ W.vacuum_one,one_pow])
  have vac : A (u) = 1 ∧ B (u) = 0 := W.independent (by
    rw [← decomp h p (u)]; simpa using unit (p:=p) (C:=C))
  have ju : J (u) = -m := by
    change 2*B (u)-m*A (u) = -m
    rw [vac.1,vac.2]; ring
  have jz : J z = m := by
    change 2*B z-m*A z=m
    rw [(W.masses h).1,(W.masses h).2]; ring
  rw [sum_insert (by simp [iu,iz]),sum_pair ne,ju,jz,← sharp] at b
  have cp : 0 < (fundamentalDiscriminant d:ℤ) := by
    have dp := Nat.pos_of_ne_zero sf.ne_zero
    unfold fundamentalDiscriminant
    split <;> positivity
  have le : J i ^ 2 ≤ 0 := by
    apply le_of_mul_le_mul_right _ cp
    linear_combination b
  exact sub_eq_zero.mp (sq_eq_zero_iff.mp (le.antisymm (sq_nonneg _)))

theorem multiplier_one (sf : Squarefree Q) : m = 1 := by
  have np := h.mass_positive
  have qp : 0 < Q := by positivity
  have e := Int.natAbs_of_nonneg qp.le
  have b := (W.conductor_bounds h (s:=1) (Int.squarefree_natAbs.mpr sf)
    (by rw [e]; ring)).1
  have le : Q ≤ (fundamentalDiscriminant (Q).natAbs : ℤ) := by
    unfold fundamentalDiscriminant
    split
    · exact e.ge
    rw [Nat.cast_mul,e,Nat.cast_ofNat]
    exact le_mul_of_one_le_left qp.le (by norm_num)
  have mp := W.mp
  have small : m^2 ≤ 1 := by
    apply le_of_mul_le_mul_right _ qp
    rw [one_mul]
    exact (mul_le_mul_of_nonneg_left le (sq_nonneg m)).trans b
  nlinarith

end Column
end Spectrum

open Spectrum
omit [Fintype (SimpleClass (Center C))] in
include h in
theorem kappa_of_squarefree_discriminant
    (irr : ¬ IsWeaklyIntegralFusion (C:=C) ℂ) (sf : Squarefree ((κ : ℤ)^2+4*N)) :
    (κ : ℤ) = N := by
  let := SimpleClass.fintype ℂ (Center C)
  obtain ⟨p,hs⟩ := h.spherical_and_pseudoUnitary_conjugate.1
  obtain ⟨m,km⟩ := h.mass_dvd_kappa irr
  obtain ⟨z,⟨W⟩⟩ := exists_column h hs irr (m:=m) (km.trans (mul_comm _ _))
  rw [km,show (N*m)^2+4*N=N*(m^2*N+4) by ring] at sf
  rw [km,W.multiplier_one h sf,mul_one]

end CatLib.IsNearIntegralAt
