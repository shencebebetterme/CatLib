/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-24 08:47:51 +08:00
-/
module

public import CatLib.FusionCategory.NearIntegral.Spectrum.RowInvolution

/-! # Ordinary restriction of each corrected row -/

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

local notation "g" => fun j : L => (Z z j - if u = j then (1:ℤ) else 0)
local notation "R" => fun i j : L => m * Z i j - B i * g j
local notation "c" => fun j : L => fun y : I => (coeff j y : ℤ)

theorem row_lower (i : L) (y : I) (hy : y ≠ ρ) :
    c i y + m * B i * n y ≤ ∑ j : L, Z i j * c j y := by
  let v := fusionUnitClass (C:=C) ℂ
  have ne : v ≠ ρ := by
    obtain ⟨U,mem⟩ := id h
    exact (mem v).mp U.unit
  have w : coeff i y + coeff z ρ * (coeff i ρ * fusionMultiplicity ℂ ρ.rep ρ.rep y.rep) ≤
      Module.finrank ℂ (y.rep ⟶ (Center.forget C).obj (z.rep ⊗ i.rep)) := by
    change _ ≤ Module.finrank ℂ (y.rep ⟶ (tensorRight i.rep.1).obj z.rep.1)
    rw [hom_finrank_image ℂ (tensorRight i.rep.1),← sum_erase_add _ _ (mem_univ ρ)]
    apply Nat.add_le_add
    rotate_left
    · apply Nat.mul_le_mul_left
      change _ ≤ Module.finrank ℂ (y.rep ⟶ (tensorLeft ρ.rep).obj i.rep.1)
      rw [hom_finrank_image ℂ (tensorLeft ρ.rep)]
      exact single_le_sum (f:=fun b : I => coeff i b * fusionMultiplicity ℂ ρ.rep b.rep y.rep)
        (fun _ _ => Nat.zero_le _) (mem_univ ρ)
    · refine le_trans ?_ (single_le_sum (fun _ _ => Nat.zero_le _)
        (mem_erase.mpr ⟨ne,mem_univ v⟩))
      change _ ≤ vacuum z * Module.finrank ℂ (y.rep ⟶ v.rep ⊗ i.rep.1)
      rw [W.vacuum_one,one_mul]
      exact le_of_eq (Linear.homCongr ℂ (Iso.refl y.rep)
        (whiskerRightIso (fusionUnitClassRepIso ℂ) i.rep.1 ≪≫ λ_ _).symm).finrank_eq
  rw [hom_finrank_image ℂ (Center.forget C),← mul_assoc,show
    fusionMultiplicity ℂ ρ.rep ρ.rep y.rep = fusionMultiplicity ℂ y.rep ρ.rep ρ.rep from
      Nat.cast_injective («R»:=ℝ) ((h.square_multiplicity hy).trans (h.fusion_natural hy))] at w
  rw [← (W.masses h).2]
  dsimp only
  refine (Int.ofNat_le.mpr w).trans (le_of_eq ?_)
  rw [Nat.cast_sum]
  apply sum_congr rfl
  intro j _
  rw [Nat.cast_mul]
  rfl

theorem row_restrict (i : L) (y : I) (hy : y ≠ ρ) :
    ∑ j : L, Z i j * c j y = c i y + m * B i * n y := by
  refine (W.row_lower h i y hy).eq_or_lt.elim Eq.symm fun bad => False.elim ?_
  have pos (l : I) (hl : l ≠ ρ) : 0 < n l := by
    have w := fusionFPDim_rep_pos ℂ l
    rw [h.fusion_natural hl] at w
    dsimp only
    exact_mod_cast w
  have t : (∑ l ∈ univ.erase ρ, (c i l + m * B i * n l)*n l) <
      ∑ l ∈ univ.erase ρ, (∑ j : L, Z i j * c j l)*n l :=
    sum_lt_sum (fun l hl => mul_le_mul_of_nonneg_right (W.row_lower h i l (mem_erase.mp hl).1)
      (pos l (mem_erase.mp hl).1).le) ⟨y,mem_erase.mpr ⟨hy,mem_univ _⟩,
        mul_lt_mul_of_pos_right bad (pos y hy)⟩
  have eq (l : I) : (c i l + m * B i * n l)*n l =
      c i l*n l + m*B i*n l^2 := by ring
  simp_rw [eq,sum_add_distrib,← mul_sum,sum_mul] at t
  rw [sum_comm] at t
  simp_rw [mul_assoc,← mul_sum] at t
  have q := (W.product_masses h i).1
  rw [mul_right_comm m N,mul_assoc] at q
  exact t.ne q.symm

theorem reduced_restrict (i : L) (y : I) (hy : y ≠ ρ) :
    ∑ j : L, R i j * c j y = m * c i y := by
  have vac : A (u) = 1 ∧ B (u) = 0 := W.independent (by
    rw [← decomp h p (u)]; simpa using unit (p:=p) (C:=C))
  have e (j : L) : Z (u) j = if j = z then 1 else 0 := by
    refine Eq.trans ?_ (W.unit_slot j)
    have a := simpleFusionMatrix_dual ℂ z
    rw [W.self_dual] at a
    exact congrArg (fun q : Matrix L L ℤ => q j (u)) a
  have a := W.row_restrict h (u) y hy
  simp only [e,ite_mul,one_mul,zero_mul,sum_ite_eq',mem_univ,ite_true,vac.2,
    mul_zero,add_zero] at a
  have w : ∑ j : L, g j * c j y = m*m*n y := by
    simp only [sub_mul,sum_sub_distrib,ite_mul,one_mul,zero_mul,sum_ite_eq,mem_univ,ite_true]
    rw [W.row_restrict h z y hy,(W.masses h).2]
    dsimp only
    rw [a]
    ring
  have t (j : L) : R i j * c j y =
      m*(Z i j*c j y) - B i*(g j*c j y) := by ring
  simp_rw [t,sum_sub_distrib,← mul_sum]
  rw [w,W.row_restrict h i y hy]
  ring

local notation "s" => fun i : L => (if A i = 0 then (-1:ℤ) else 1)

theorem partner_restrict (i j : L)
    (e : ∀ k, R i k = if j = k then m * s i else 0) (y : I) (hy : y ≠ ρ) :
    coeff j y = coeff i y := by
  have w := W.reduced_restrict h i y hy
  simp only [e,ite_mul,zero_mul,sum_ite_eq,mem_univ,ite_true,mul_assoc] at w
  have t := mul_left_cancel₀ W.mp.ne' w
  split at t <;> simp only [neg_one_mul,one_mul] at t <;> omega

local notation "θ" => twistScalar ℂ (r)
variable {U : ClosedSimpleClasses ℂ C} (mem : ∀ i, U.mem i ↔ i ≠ ρ)
local notation "T" => (U.tensorPreimage (Center.forget C)).centralizer
include mem


theorem row_involution (mass : N * (F : ℤ) = m^2*P)
    (i : L) (hi : (T).mem i) (dv : m ∣ B i) :
    ∃ j : L, (T).mem j ∧ m ∣ B j ∧ θ j = θ i ∧
      (∀ y : I, y ≠ ρ → coeff j y = coeff i y) ∧
      s i * B j = m * A i - B i ∧
      (∀ k, R i k = if j = k then m * s i else 0) ∧
      ∀ k, R j k = if i = k then m * s j else 0 := by
  obtain ⟨j,hj,d,t,_,b,e⟩ := W.partner_exists h mem mass i hi dv
  exact ⟨j,hj,d,t,W.partner_restrict h i j e,b,e,W.partner_swap h mem mass i j hi hj d e⟩

omit mem in
theorem exceptional_dvd (sf : Squarefree (m^2*N+4)) (i : L) (a : 0 < A i) :
    m ∣ B i := by
  rcases W.extreme h sf i a with e|e|e
  · rw [e]; exact dvd_zero _
  · rw [← sub_eq_zero.mp e]; exact dvd_mul_right _ _
  have odd : Odd m := by
    by_contra bad
    obtain ⟨k,hk⟩ := Int.not_odd_iff_even.mp bad
    have unit : IsUnit (2:ℤ) := sf 2 ⟨k^2*N+1,by rw [hk]; ring⟩
    norm_num [Int.isUnit_iff] at unit
  obtain ⟨k,hk⟩ := odd
  refine ⟨B i - k*A i,?_⟩
  linear_combination -k*e - B i*hk

theorem squarefree_involution (sf : Squarefree (m^2*N+4))
    (i : L) (hi : (T).mem i) (a : 0 < A i) :
    ∃ j : L, (T).mem j ∧ θ j = θ i ∧
      (∀ y : I, y ≠ ρ → coeff j y = coeff i y) ∧ B j = m * A i - B i ∧
      (∀ k, R i k = if j = k then m else 0) ∧
      ∀ k, R j k = if i = k then m else 0 := by
  have mass := (W.square_coefficient_iff h mem).mp (W.square_coefficient h mem (W.extreme h sf))
  obtain ⟨j,hj,d,t,aj,b,e⟩ := W.partner_exists h mem mass i hi (W.exceptional_dvd h sf i a)
  refine ⟨j,hj,t,W.partner_restrict h i j e,?_,?_,?_⟩
  · simpa only [ite_eq_right a.ne',one_mul] using b
  · simpa only [ite_eq_right a.ne',mul_one] using e
  · simpa only [ite_eq_right (aj.trans_ne a.ne'),mul_one] using W.partner_swap h mem mass i j hi hj d e

end Column
end Spectrum
end CatLib.IsNearIntegralAt
