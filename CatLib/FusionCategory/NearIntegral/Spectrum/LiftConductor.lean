/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-24 09:17:54 +08:00
-/
module

public import CatLib.FusionCategory.NearIntegral.Spectrum.MugerIndex
public import CatLib.FusionCategory.MugerTwist

/-! # Bounding the ordinary lifts whose twists have small order -/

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

local notation "T" => twistScalar ℂ (r)
local notation "J" => fun i : L => 2*B i-m*A i
local notation "R" => (x-W.σ x)
local notation "Q" => (N*(m^2*N+4) : ℤ)
open QuadraticCharacter

theorem fixed_lift_bound {d : ℕ} {s : ℤ} (sf : Squarefree d) (sq : Q = d*s^2)
    (e l : ℕ) (dvd : e ∣ fundamentalDiscriminant d) (cop : e.Coprime l)
    (t : Finset L) (ordinary : ∀ i ∈ t, B i = 0) (fix : ∀ i ∈ t, T i ^ l = 1) :
    (∑ i ∈ t, A i ^ 2) * m^2 * (e:ℤ) ≤ Q := by
  obtain ⟨π,tw,ae,pair⟩ := W.twist_permutation h
  have b (i : L) (hi : i ∈ t) : B (π i) = m*A i ∧ m*A i ≠ 0 := by
    have di : D i = A i := by
      rw [show D i = _ from decomp h p i,ordinary i hi]
      simp
    have nz := di.symm.trans_ne (W.nz i)
    have c := pair i
    rw [← ae i] at c
    have q := mul_left_cancel₀ nz c
    rw [W.decomp_move h (π i),← ae i,show D i = _ from decomp h p i,ordinary i hi] at q
    have z0 := (W.independent q).2
    exact ⟨(sub_eq_zero.mp z0.symm).symm,mul_ne_zero W.mp.ne' (by exact_mod_cast nz)⟩
  have dis : Disjoint t (t.image π) := by
    apply disjoint_left.mpr
    intro j hj hj'
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hj'
    exact (b i hi).2 ((b i hi).1.symm.trans (ordinary _ hj))
  have w := (W.conductor_estimates h sf sq).1 e l dvd cop (t ∪ t.image π) (by
    intro j hj
    rcases mem_union.mp hj with a|a
    · exact fix _ a
    obtain ⟨i,hi,rfl⟩ := mem_image.mp a
    rw [← tw,← map_pow,← map_pow,fix i hi,map_one,map_one])
  have v : (∑ i ∈ t, J i ^ 2) = (∑ i ∈ t, A i ^ 2) * m^2 := by
    rw [sum_mul]
    refine sum_congr rfl fun i hi => ?_
    change (2*B i-m*A i)^2 = _
    rw [ordinary _ hi]; ring
  have y : (∑ i ∈ t, J (π i) ^ 2) = (∑ i ∈ t, A i ^ 2) * m^2 := by
    rw [sum_mul]
    refine sum_congr rfl fun i hi => ?_
    change (2*B (π i)-m*A (π i))^2 = _
    rw [(b i hi).1,← ae]; ring
  rw [sum_union dis,sum_image π.injective.injOn,v,y,add_mul] at w
  omega

omit W in
theorem nonselfdual_lift (irr : ¬ IsWeaklyIntegralFusion (C:=C) ℂ) (odd : Odd N)
    (i : L) (b : coeff i ρ = 0) (ne : i ≠ u) : dual i ≠ i := by
  obtain ⟨y,hy,ny,⟨e⟩⟩ := h.nonunit_ordinary_restriction irr i b ne
  let : Simple i.rep.1 := Simple.of_iso e.symm
  intro eq
  let t : i.rep.1 ≅ (i.rep.1ᘁ : C) := (Center.forget C).mapIso
    (eqToIso (congrArg SimpleClass.rep eq.symm) ≪≫
    @SimpleClass.repOfIso _ _ _ (i.repᘁ : Center C) (simple_rightDual ℂ i.rep))
  obtain ⟨p,hs⟩ := h.spherical_and_pseudoUnitary_conjugate.1
  have two := h.ordinary_indicator_zero p odd y hy ny
  rw [secondIndicator_iso p e] at two
  rcases secondIndicator_selfDual p _ t with sign|sign <;> rw [sign] at two <;> norm_num at two

theorem small_conductor_defect (irr : ¬ IsWeaklyIntegralFusion (C:=C) ℂ) (odd : Odd N)
    {d : ℕ} {s : ℤ} (sf : Squarefree d) (sq : Q = d*s^2) (od : Odd d)
    (small : s^2 < 3*m^2)
    {U : ClosedSimpleClasses ℂ C} (mem : ∀ i, U.mem i ↔ i ≠ ρ) :
    IsMugerNondegenerate (U.tensorPreimage (Center.forget C)).Category := by
  let V := U.tensorPreimage (Center.forget C)
  apply V.nondegenerate_of_twist_sq (r)
  intro i hi fix
  by_contra ne
  have b := (preimage mem i).mp hi
  have diff := nonselfdual_lift h irr odd i b ne
  have un : dual (u) = u := by
    apply (simpleFusionMatrix_linearIndependent ℂ).injective
    rw [simpleFusionMatrix_dual,simpleFusionMatrix_unit,Matrix.transpose_one]
  have nu : dual i ≠ u := fun e => ne ((fusionDualClass_involutive ℂ).injective (e.trans un.symm))
  have dv : d ∣ fundamentalDiscriminant d := by unfold fundamentalDiscriminant; split <;> simp
  have w := W.fixed_lift_bound h sf sq d 2 dv (Nat.coprime_two_right.mpr od)
    {dual i,i,u} (by
      intro j hj
      have e : V.mem j := by
        simp only [mem_insert,mem_singleton] at hj
        rcases hj with rfl|rfl|rfl
        · exact V.dual _ hi
        · exact hi
        · exact V.unit
      dsimp only; exact_mod_cast (preimage mem j).mp e) (by
      intro j hj
      simp only [mem_insert,mem_singleton] at hj
      rcases hj with rfl|rfl|rfl
      · rw [ribbonTwist_dual_over,fix]
      · exact fix
      rw [twistScalar_vacuum_over,one_pow])
  have pos (j : L) (hj : V.mem j) : 1 ≤ A j ^ 2 := by
    have nz : A j ≠ 0 := by
      intro a
      apply W.nz j
      rw [show D j = _ from decomp h p j,a]
      simp [(preimage mem j).mp hj]
    have := sq_pos_of_ne_zero nz
    omega
  rw [sum_insert (by simp [diff,nu]),sum_pair ne,sq,mul_comm _ (d:ℤ)] at w
  have dp : (0:ℤ) < d := by exact_mod_cast Nat.pos_of_ne_zero sf.ne_zero
  have bound := le_of_mul_le_mul_left w dp
  nlinarith only [mul_le_mul_of_nonneg_right (add_le_add (pos _ (V.dual _ hi))
    (add_le_add (pos _ hi) (pos _ V.unit))) (sq_nonneg m),bound,small]

omit W h [Fintype (SimpleClass C)] [Fintype (SimpleClass (Center C))] in
private theorem radicand {nn m s t : ℤ} (odd : Odd nn) (sf : Squarefree (m^2*nn+4))
    (mass : nn = t*s^2) (st : Squarefree t) (np : 0 < nn) :
    ∃ d : ℕ, Squarefree d ∧ Odd d ∧ nn*(m^2*nn+4) = d*s^2 := by
  have om : Odd m := by
    by_contra bad
    obtain ⟨k,hk⟩ := Int.not_odd_iff_even.mp bad
    have v : IsUnit (2:ℤ) := sf 2 ⟨k^2*nn+1,by rw [hk]; ring⟩
    norm_num [Int.isUnit_iff] at v
  have ot := (Int.odd_mul.mp (mass ▸ odd : Odd (t*s^2))).1
  have tp := pos_of_mul_pos_left (mass ▸ np : 0 < t*s^2) (sq_nonneg _)
  have cp : IsCoprime t 2 := by
    obtain ⟨k,e⟩ := ot
    exact ⟨1,-k,by linear_combination e⟩
  have cn : IsCoprime t (m^2*nn+4) := by
    obtain ⟨v,y,e⟩ : IsCoprime t 4 := by convert cp.pow_right («n»:=2) using 1; norm_num
    rw [mass]
    exact ⟨v-y*m^2*s^2,y,by linear_combination e⟩
  have sq : Squarefree (t*(m^2*nn+4)) := squarefree_mul_iff.mpr ⟨cn.isRelPrime,st,sf⟩
  have val := Int.natAbs_of_nonneg (show 0 ≤ t*(m^2*nn+4) by positivity)
  refine ⟨_,Int.squarefree_natAbs.mpr sq,?_,?_⟩
  · rw [← Int.odd_coe_nat,val]
    exact ot.mul (((show Odd (m^2) from om.pow).mul odd).add_even (by decide))
  rw [val,mul_right_comm t,mass]

end Column
end Spectrum
open Spectrum
include h

omit [Fintype (SimpleClass (Center C))] in
theorem central_lifts_of_square_part (irr : ¬ IsWeaklyIntegralFusion (C:=C) ℂ)
    {m : ℤ} (km : (κ : ℤ) = m*N) (sf : Squarefree (m^2*N+4)) (odd : Odd N)
    {s t : ℤ} (mass : N = t*s^2) (st : Squarefree t) (small : s^2 < 3*m^2)
    (i : I) (hi : i ≠ ρ) :
    ∃ Z : Center C, Nonempty (i.rep ≅ Z.1) := by
  let := SimpleClass.fintype ℂ (Center C)
  obtain ⟨p,hs⟩ := h.spherical_and_pseudoUnitary_conjugate.1
  obtain ⟨z,⟨W⟩⟩ := exists_column h hs irr km
  obtain ⟨d,sd,od,sq⟩ := Column.radicand odd sf mass st h.mass_positive
  obtain ⟨U,mem⟩ := id h
  exact h.central_lifts_of_nondegenerate mem irr km sf odd
    (W.small_conductor_defect h irr odd sd sq od small mem) i hi

omit [Fintype (SimpleClass (Center C))] in
/-- A criterion using only the ordinary dimension and the multiplicity
of the exceptional simple in its own square. -/
theorem commutative_of_square_part (irr : ¬ IsWeaklyIntegralFusion (C:=C) ℂ)
    {m : ℤ} (km : (κ : ℤ) = m*N) (sf : Squarefree (m^2*N+4)) (odd : Odd N)
    {s t : ℤ} (mass : N = t*s^2) (st : Squarefree t) (small : s^2 < 3*m^2) :
    IsMulCommutative (GrothendieckRing C) :=
  h.commutative_of_central_lifts (h.central_lifts_of_square_part irr km sf odd mass st small)

end CatLib.IsNearIntegralAt
