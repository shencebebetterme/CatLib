/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-24 08:57:26 +08:00
-/
module

public import CatLib.FusionCategory.NearIntegral.Spectrum.PureDenominator
public import CatLib.FusionCategory.NearIntegral.Spectrum.OddIndicator

/-! # A divisibility obstruction from the difference of two twist moments -/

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

theorem twist_difference (odd : Odd N) :
    ∑ i : L, (T i ^ 2 - T i) * (J i : ℂ)^2 =
      4*secondIndicator p ρ.rep * R := by
  have two := (W.twist_second h).2
  rw [h.ordinary_indicator p odd] at two
  simp_rw [sub_mul,sum_sub_distrib]
  rw [two,(W.twist_first h).2]
  ring

theorem twist_divisor (odd : Odd N) {d : ℤ} (ne : d ≠ 0)
    (dv : ∀ i : L, T i ≠ 1 → d ∣ J i ^ 2) :
    d^2 ∣ 16*Q := by
  have dn : (d:ℂ) ≠ 0 := by exact_mod_cast ne
  have s : IsIntegral ℤ ((4*secondIndicator p ρ.rep * R) / d) := by
    rw [← W.twist_difference h odd,sum_div]
    apply IsIntegral.sum
    intro i _
    by_cases t : T i = 1
    · rw [t,one_pow,sub_self,zero_mul,zero_div]
      exact isIntegral_zero
    have it : IsIntegral ℤ (T i) := IsIntegral.of_pow (ribbonTwistLevel_pos (r))
      (by rw [(ribbonTwistLevel_dvd_iff (r) _).mp (dvd_refl _) i]; exact isIntegral_one)
    obtain ⟨k,e⟩ := dv i t
    rw [mul_div_assoc,← Int.cast_pow,e,Int.cast_mul,mul_div_cancel_left₀ _ dn]
    exact ((it.pow 2).sub it).mul (isIntegral_intCast _)
  have sd : fusionDualClass ℂ ρ = ρ := h.basedRing.selfDual
  have e : ρ.rep ≅ (ρ.repᘁ : C) := eqToIso (congrArg SimpleClass.rep sd.symm) ≪≫
    @SimpleClass.repOfIso _ _ _ (ρ.repᘁ : C) (simple_rightDual ℂ ρ.rep)
  have v : secondIndicator p ρ.rep ^ 2 = 1 := by
    rcases secondIndicator_selfDual p _ e with t|t <;> rw [t] <;> norm_num
  apply dvd_cast (pow_ne_zero 2 ne)
  have q := s.pow 2
  rw [div_pow,mul_pow,mul_pow,v,W.radical_square] at q
  simpa only [Int.cast_mul,Int.cast_pow,Int.cast_ofNat,mul_one,show (4:ℂ)^2=16 by norm_num] using q

theorem trivial_lift_mass (triv : ∀ i : L, B i = 0 → i = u) :
    P = 1 := by
  have vac : A (u) = 1 ∧ B (u) = 0 := W.independent (by
    rw [← decomp h p (u)]; simpa using unit (p:=p) (C:=C))
  rw [sum_eq_single_of_mem (u) (mem_univ _),weight_eq,ite_eq_left vac.2,vac.1,one_pow]
  intro i _ ne
  rw [weight_eq,ite_eq_right (mt (triv i) ne)]

variable {U : ClosedSimpleClasses ℂ C} (mem : ∀ i, U.mem i ↔ i ≠ ρ)
local notation "H" => (U.tensorPreimage (Center.forget C)).centralizer

include mem in
theorem trivial_lift_centralizer (triv : ∀ i : L, B i = 0 → i = u)
    (i : L) : (H).mem i := by
  have vac : A (u) = 1 ∧ B (u) = 0 := W.independent (by
    rw [← decomp h p (u)]; simpa using unit (p:=p) (C:=C))
  by_contra bad
  have e := W.ordinary_link mem i
  rw [ite_eq_right bad,sum_eq_single_of_mem (u) (mem_univ _),ite_eq_left vac.2,
    sMatrix_swap (r) i (u),sMatrix_vacuum,ribbonTrace_id_eq_ribbonSimpleDimension,
    W.dim_eq,unit (p:=p),one_mul] at e
  · exact W.nz i e
  · intro j _ ne
    rw [ite_eq_right (mt (triv j) ne)]

omit W h [Fintype (SimpleClass C)] [Fintype (SimpleClass (Center C))] in
private theorem odd_four {a : ℤ} (odd : Odd a) (big : 1 < a) (d : a ∣ 4) : False := by
  obtain ⟨k,e⟩ := odd
  have cp : IsCoprime a 2 := ⟨1,-k,by linear_combination e⟩
  have co : IsCoprime a 4 := by convert cp.pow_right («n»:=2) using 1; norm_num
  have t : a ∣ 1 := co.dvd_of_dvd_mul_right (by simpa using d : a ∣ 1*4)
  exact big.not_ge (Int.le_of_dvd (by norm_num) t)

theorem nontrivial_lift (sf : Squarefree (m^2*N+4)) (odd : Odd N) (big : 1 < N) :
    ∃ i : L, i ≠ u ∧ coeff i ρ = 0 := by
  have np : 3 ≤ N := by obtain ⟨k,e⟩ := odd; omega
  by_contra! missing
  have triv (j : L) (b : B j = 0) : j = u :=
    of_not_not fun ne => missing j ne (by dsimp only at b; exact_mod_cast b)
  obtain ⟨U,mem⟩ := id h
  have eq := W.trivial_lift_mass h triv
  have all := W.trivial_lift_centralizer h mem triv
  have mass := (W.square_coefficient_iff h mem).mp (W.square_coefficient h mem (W.extreme h sf))
  have large : 3*P ≤ m^2 := by
    have e : (0:ℤ) < F := by exact_mod_cast W.positive h
    have w := le_mul_of_one_le_right h.mass_positive.le (show (1:ℤ) ≤ F by omega)
    rw [eq,mul_one] at mass
    rw [eq]; omega
  have div : (4*N)^2 ∣ 16*Q := by
    apply W.twist_divisor h odd (by have := h.mass_positive; positivity)
    intro i ti
    have nz (j : L) (tj : T j ≠ 1) (b : B j = 0) : False := by
      apply tj
      rw [triv j b]
      simpa only [vacuum_unit,Nat.cast_one,mul_one] using
        twist_fixed p (r) (centerBraidingTwist_induced p) (u)
    rcases (ordinary_nonneg (ρ:=ρ) i).eq_or_lt with a|a
    · have bi : B i ≠ 0 := nz i ti
      have w := W.square_coefficient h mem (W.extreme h sf) i
      rw [ite_eq_right (W.pure_ne h i a.symm).1.symm,sub_zero,ite_eq_left (all i),eq,mul_one] at w
      have gi : Z z i ≠ 0 := by
        intro t
        dsimp only at t
        rw [t,mul_zero] at w
        exact mul_ne_zero W.mp.ne' bi w.symm
      have d := W.pure_index h sf odd (by rw [eq]; omega) large i a.symm gi
      rw [eq,one_pow,one_mul] at d
      change 4*N ∣ (2*B i-m*A i)^2
      rw [← a,mul_zero,sub_zero,mul_pow]
      exact mul_dvd_mul (by norm_num) d
    rcases W.extreme h sf i a with b|b|b
    · exact (nz i ti b).elim
    · obtain ⟨j,_,t,_,e,_⟩ := W.squarefree_involution h mem sf i (all i) a
      exact (nz j (t.trans_ne ti) (e.trans b)).elim
    · change 4*N ∣ (2*B i-m*A i)^2
      rw [show 2*B i-m*A i = 0 by linear_combination b,zero_pow (by decide : (2:ℕ) ≠ 0)]
      exact dvd_zero _
  obtain ⟨k,e⟩ := div
  have d : N ∣ 4 := by
    refine ⟨k-m^2,?_⟩
    apply mul_left_cancel₀ (mul_ne_zero (by norm_num : (16:ℤ) ≠ 0) h.mass_positive.ne')
    linear_combination e
  exact odd_four odd big d

end Column
end Spectrum
open Spectrum
include h

theorem nonunit_ordinary_restriction (irr : ¬ IsWeaklyIntegralFusion (C:=C) ℂ)
    (i : L) (b : coeff i ρ = 0) (ne : i ≠ fusionUnitClass ℂ) :
    ∃ y : I, y ≠ ρ ∧ y ≠ fusionUnitClass ℂ ∧ Nonempty (y.rep ≅ i.rep.1) := by
  let := (IsMultifusionCategory.semisimple (k:=ℂ) i.rep.1).simple_of_end_finrank_one ℂ
    (by simpa only [ite_true,eq_self] using ordinary_hom h irr i i b b)
  let y := SimpleClass.of i.rep.1
  let e : y.rep ≅ i.rep.1 := SimpleClass.repOfIso _
  have q (j : I) : coeff i j = if j = y then 1 else 0 :=
    (Linear.homCongr ℂ (Iso.refl _) e.symm).finrank_eq.trans (simpleClass_hom_finrank ℂ j y)
  refine ⟨y,?_,?_,⟨e⟩⟩
  · intro bad
    rw [q,ite_eq_left bad.symm] at b
    contradiction
  intro bad
  let v := fusionUnitClass (C:=Center C) ℂ
  let ev : v.rep.1 ≅ y.rep :=
    (Center.forget C).mapIso (fusionUnitClassRepIso ℂ) ≪≫
    (fusionUnitClassRepIso ℂ).symm ≪≫ eqToIso (congrArg SimpleClass.rep bad.symm)
  have bv : coeff v ρ = 0 :=
    (Linear.homCongr ℂ (Iso.refl _) (ev ≪≫ e)).finrank_eq.trans b
  have t := ordinary_hom h irr v i bv b
  rw [ite_eq_right ne.symm,(Linear.homCongr ℂ ev (Iso.refl i.rep.1)).finrank_eq] at t
  have w : coeff i y = 0 := t
  rw [q,ite_eq_left rfl] at w
  contradiction

omit [Fintype (SimpleClass (Center C))] in
/-- In odd ordinary dimension greater than one, squarefreeness of the
reduced discriminant forces a nonunit ordinary simple with a half-braiding. -/
theorem exists_nontrivial_ordinary_lift (irr : ¬ IsWeaklyIntegralFusion (C:=C) ℂ)
    {m : ℤ} (km : (κ : ℤ) = m*N) (sf : Squarefree (m^2*N+4))
    (odd : Odd N) (big : 1 < N) :
    ∃ y : I, y ≠ ρ ∧ y ≠ fusionUnitClass ℂ ∧ ∃ Z : Center C, Nonempty (y.rep ≅ Z.1) := by
  let := SimpleClass.fintype ℂ (Center C)
  obtain ⟨p,hs⟩ := h.spherical_and_pseudoUnitary_conjugate.1
  obtain ⟨z,⟨W⟩⟩ := exists_column h hs irr km
  obtain ⟨i,ne,b⟩ := W.nontrivial_lift h sf odd big
  obtain ⟨y,hy,ny,e⟩ := h.nonunit_ordinary_restriction irr i b ne
  exact ⟨y,hy,ny,i.rep,e⟩

end CatLib.IsNearIntegralAt
