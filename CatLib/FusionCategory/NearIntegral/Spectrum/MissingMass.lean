/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-24 07:07:23 +08:00
-/
module

public import CatLib.FusionCategory.NearIntegral.Spectrum.PureTail
public import CatLib.FusionCategory.NearIntegral.Spectrum.FourthTest

/-! # The contribution of ordinary simples without a central lift -/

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
local notation "g" => fun j : L => (fusionMultiplicity ℂ z.rep z.rep (SimpleClass.rep j) : ℤ)
include W


local notation "K" => fun i : L => traceValue N m (A i) (B i)
local notation "F" => fusionMultiplicity ℂ z.rep z.rep z.rep

local notation "Z" => fun i j : L =>
  fusionMultiplicity ℂ z.rep (SimpleClass.rep i) (SimpleClass.rep j)
include h



local notation "Fus" => fun i b j : L =>
  (fusionMultiplicity ℂ (SimpleClass.rep i) (SimpleClass.rep b) (SimpleClass.rep j) : ℤ)

local notation "M" => m^2*N
local notation "P" => (univ.filter fun j : L => A j = 0)
local notation "J" => fun j : L => m*A j - B j

omit W in
theorem product_lower (i b : L) (y : I) (hy : y ≠ ρ) :
    B i * B b * n y ≤ ∑ j : L, Fus i b j * (coeff j y : ℤ) := by
  have w : coeff i ρ * (coeff b ρ * fusionMultiplicity ℂ ρ.rep ρ.rep y.rep) ≤
      Module.finrank ℂ (y.rep ⟶ (Center.forget C).obj (i.rep ⊗ b.rep)) := by
    change _ ≤ Module.finrank ℂ (y.rep ⟶ (tensorRight b.rep.1).obj i.rep.1)
    rw [hom_finrank_image ℂ (tensorRight b.rep.1)]
    refine le_trans ?_ (single_le_sum (fun _ _ => Nat.zero_le _) (mem_univ ρ))
    apply Nat.mul_le_mul_left
    change _ ≤ Module.finrank ℂ (y.rep ⟶ (tensorLeft ρ.rep).obj b.rep.1)
    rw [hom_finrank_image ℂ (tensorLeft ρ.rep)]
    refine le_trans ?_ (single_le_sum (fun _ _ => Nat.zero_le _) (mem_univ ρ))
    exact le_rfl
  rw [hom_finrank_image ℂ (Center.forget C),← mul_assoc,show
    fusionMultiplicity ℂ ρ.rep ρ.rep y.rep = fusionMultiplicity ℂ y.rep ρ.rep ρ.rep from
      Nat.cast_injective (R:=ℝ) ((h.square_multiplicity hy).trans (h.fusion_natural hy))] at w
  dsimp only
  exact_mod_cast w

omit W h [Fintype (SimpleClass (Center C))] in
private theorem ratio_aux {nn m a b k t : ℤ} (np : 0 < nn)
    (ap : 0 < a) (bp : 0 ≤ b) (cp : 0 ≤ m*a-b) (kt : k ≤ t) (tp : 0 ≤ t)
    (eq : k*(a^2+nn*b*(m*a-b)) = nn*(m*a-2*b)^2) :
    (m^2*nn-t)*a ≤ nn*(t+4)*m*(m*a-b) := by
  have e : (m^2*nn-k)*a^2 = nn*(k+4)*b*(m*a-b) := by linear_combination -eq
  have q := mul_le_mul_of_nonneg_right kt (sq_nonneg a)
  have rr := mul_nonneg (show 0 ≤ nn*(t+4) by positivity) (sq_nonneg (m*a-b))
  apply le_of_mul_le_mul_right _ ap
  have d := mul_le_mul_of_nonneg_right kt (show 0 ≤ nn*b*(m*a-b) by positivity)
  linear_combination e + q + d + rr

local notation "Out" => fun s : Finset I => ∑ y ∈ s, n y ^ 2
local notation "part" => fun (s : Finset I) (j : L) =>
    ∑ y ∈ s, (coeff j y : ℤ) * n y
local notation "Miss" => fun (s : Finset I) =>
    ∀ y ∈ s, y ≠ ρ ∧ ¬ ∃ l : L, coeff l ρ = 0 ∧ coeff l y ≠ 0
local notation "TraceCap" => fun (t : ℤ) =>
    ∀ k : ℤ, 0 < k → k < M → k*(k+3)^2 < (M)^2 → k ≤ t

theorem outside_ratio (s : Finset I) (hs : Miss s) (j : L)
    (t : ℤ) (tp : 0 ≤ t) (tm : t ≤ M) (ht : TraceCap t) :
    ((M)-t) * part s j ≤ N*(t+4)*m*(if A j = 0 then 0 else J j) := by
  obtain ⟨π,sw⟩ := W.signed
  by_cases cy : ∃ y ∈ s, coeff j y ≠ 0
  · obtain ⟨y,ys,cy⟩ := cy
    obtain ⟨hy,miss⟩ := hs y ys
    have a := positive_mass h hy cy
    have ec := (W.pair_of_pos h j _ (sw j) a).2
    have bj : B j ≠ 0 := fun e => miss ⟨j,by dsimp only at e; exact_mod_cast e,cy⟩
    have cj : B (π j) ≠ 0 := by
      intro e
      exact miss (W.partner_coeff h j (sub_eq_zero.mp (ec.trans e)).symm y hy cy)
    have kt : K j ≤ t := by
      rcases W.trace_range h j _ (sw j) with ⟨q,_⟩|⟨_,q|q⟩
      · rw [weight_eq,weight_eq,ite_eq_right bj,ite_eq_right cj,add_zero] at q
        exact False.elim ((pow_ne_zero 2 a.ne') q)
      · exact q.symm ▸ tp
      rcases (W.trace_nonneg h j).eq_or_lt with e|e
      · exact e ▸ tp
      exact ht _ e q.1 q.2
    rw [ite_eq_right a.ne']
    apply le_trans _ (ratio_aux h.mass_positive a (Int.natCast_nonneg _) (by
      rw [ec]; exact Int.natCast_nonneg _) kt tp (W.trace_eq h j a).2)
    apply mul_le_mul_of_nonneg_left _ (sub_nonneg.mpr tm)
    exact sum_le_sum_of_subset_of_nonneg
      (show s ⊆ univ.erase ρ from fun y ys => mem_erase.mpr ⟨(hs y ys).1,mem_univ _⟩)
      (fun _ _ _ => by dsimp only; positivity)
  push Not at cy
  have zero : part s j = 0 := sum_eq_zero fun y ys => by rw [cy y ys]; simp
  rw [zero,mul_zero]
  have np := h.mass_positive
  have mp := W.mp
  apply mul_nonneg (by positivity)
  split
  · exact le_rfl
  rename_i ne
  have a := (ordinary_nonneg (ρ:=ρ) j).lt_of_ne (Ne.symm ne)
  rw [show J j = _ from (W.pair_of_pos h j _ (sw j) a).2]
  exact Int.natCast_nonneg _

omit W in
theorem outside_product (s : Finset I) (hs : Miss s) (i b : L) :
    B i * B b * Out s ≤ ∑ j : L, Fus i b j * part s j := by
  simp only [mul_sum]
  rw [sum_comm (s:=univ) (t:=s)]
  apply sum_le_sum
  intro y ys
  have e := mul_le_mul_of_nonneg_right (product_lower h i b y (hs y ys).1)
    (Int.natCast_nonneg (fusionMultiplicity ℂ y.rep ρ.rep ρ.rep))
  simp only [sum_mul,mul_assoc] at e
  simpa only [sq,mul_assoc] using e

theorem outside_gap (s : Finset I) (hs : Miss s) (i b : L) (a : A i = 0)
    (t : ℤ) (tp : 0 ≤ t) (tm : t ≤ M) (ht : TraceCap t) :
    ((M)-t)*(B i * B b * Out s) ≤ N*(t+4)*m*
      ((∑ j ∈ P, Fus i b j * B j) - B i * A b) := by
  have e : (∑ j ∈ P, Fus i b j * B j) - B i * A b =
      ∑ j : L, Fus i b j * (if A j = 0 then 0 else J j) := by
    rw [sub_eq_add_neg,← W.pure_product h i b a,sum_filter,← sum_add_distrib]
    apply sum_congr rfl
    intro j _
    change _ + Fus i b j * (m*A j-B j) = _
    split
    · rename_i h0
      rw [h0];ring
    · rw [zero_add]
  rw [e]
  refine (mul_le_mul_of_nonneg_left (outside_product h s hs i b) (sub_nonneg.mpr tm)).trans ?_
  rw [mul_sum (s:=univ),mul_sum (s:=univ)]
  apply sum_le_sum
  intro j _
  rw [mul_left_comm,mul_left_comm _ (Fus i b j)]
  exact mul_le_mul_of_nonneg_left (W.outside_ratio h s hs j t tp tm ht) (Int.natCast_nonneg _)

omit W in
theorem outside_exists (irr : ¬ IsWeaklyIntegralFusion (C:=C) ℂ) (b : L) (v : 1 < vacuum b) :
    ∃ s : Finset I, Miss s ∧ ((vacuum b : ℤ)^2 - 1)*N ≤ (vacuum b : ℤ)^2 * Out s := by
  obtain ⟨T,hc,off,lift⟩ := h.lifted_subring irr
  let U := univ.filter T.mem
  have sub : U ⊆ univ.erase ρ := by
    intro y hy
    exact mem_erase.mpr ⟨fun e => off (e ▸ (mem_filter.mp hy).2),mem_univ _⟩
  refine ⟨univ.erase ρ \ U,?_,?_⟩
  · intro y hy
    obtain ⟨out,miss⟩ := mem_sdiff.mp hy
    have ne := (mem_erase.mp out).1
    exact ⟨ne,fun e => miss (mem_filter.mpr ⟨mem_univ _,lift y ne
      ((has_lift_iff h irr y ne).mpr e)⟩)⟩
  have eq : Out (univ.erase ρ \ U) + Out U = N := sum_sdiff sub
  have c := h.central_index T irr off hc b v
  linear_combination c - (vacuum b : ℤ)^2*eq

local notation "Yields" => fun i b : L => ∑ j ∈ P, Fus i b j * B j

theorem weighted_excess (irr : ¬ IsWeaklyIntegralFusion (C:=C) ℂ)
    (i b : L) (a : A i = 0) (v : 1 < vacuum b)
    (t : ℤ) (tp : 0 ≤ t) (tm : t ≤ M) (ht : TraceCap t) :
    ((M)-t)*B i*((vacuum b : ℤ)^2-1) ≤
      (t+4)*vacuum b*(Yields i b - 2*B i*vacuum b) := by
  obtain ⟨s,hs,sz⟩ := outside_exists h irr b v
  have e := W.outside_gap h s hs i b a t tp tm ht
  have mass := W.repeated_mass h irr b v
  have w := h.repeated_weight irr b v
  rw [W.k] at w
  have np := h.mass_positive
  have mp := W.mp
  have vp : 0 < (vacuum b : ℤ) := by omega
  have bi : 0 ≤ B i := Int.natCast_nonneg _
  have op : 0 ≤ Out s := sum_nonneg fun _ _ => sq_nonneg _
  have nn := sub_nonneg.mpr tm
  have l := mul_le_mul_of_nonneg_left sz (show 0 ≤ ((M)-t)*B i*m by positivity)
  have q := mul_le_mul_of_nonneg_left w (show 0 ≤ ((M)-t)*B i*Out s*vacuum b by positivity)
  have d := mul_le_mul_of_nonneg_left e (show 0 ≤ (vacuum b : ℤ)*N by positivity)
  have r0 := mul_le_mul_of_nonneg_left mass
    (show 0 ≤ N^2*m*(t+4)*vacuum b*B i by positivity)
  apply le_of_mul_le_mul_left _ (show 0 < N^2*m by positivity)
  linear_combination (N)*l + q + d + r0

local notation "R" => remaining ρ z
local notation "Tail" => fun (i : L) (d : ℕ) =>
    ∑ j ∈ P, (if d ≤ R i j then (R i j : ℤ) else 0) * B j

theorem single_tail (i b : L) (a : A i = 0) (v : 1 < vacuum b) :
    (vacuum b : ℤ) * Yields i b ≤ Tail i 2 := by
  change (vacuum b : ℤ) * (∑ j ∈ P, Fus i b j * B j) ≤ _
  rw [mul_sum]
  apply sum_le_sum
  intro j _
  rw [← mul_assoc]
  apply mul_le_mul_of_nonneg_right _ (Int.natCast_nonneg _)
  refine le_trans ?_ (W.remaining_tail h i j a 2 le_rfl)
  exact single_le_sum (f:=fun k : L => (vacuum k : ℤ) * Fus i k j)
    (fun _ _ => by dsimp only; positivity) (mem_filter.mpr ⟨mem_univ b,v⟩)

theorem repeated_tail (irr : ¬ IsWeaklyIntegralFusion (C:=C) ℂ)
    (i b : L) (a : A i = 0) (v : 1 < vacuum b)
    (t : ℤ) (tp : 0 ≤ t) (tm : t ≤ M) (ht : TraceCap t) :
    B i * (2*(t+4)*(vacuum b : ℤ)^2 + ((M)-t)*((vacuum b : ℤ)^2-1)) ≤
      (t+4)*Tail i 2 := by
  have e := W.weighted_excess h irr i b a v t tp tm ht
  have f := mul_le_mul_of_nonneg_left (W.single_tail h i b a v) (show 0 ≤ t+4 by omega)
  linear_combination e + f

theorem commutative_of_weighted_tail (irr : ¬ IsWeaklyIntegralFusion (C:=C) ℂ)
    (i : L) (a : A i = 0) (t : ℤ) (tp : 0 ≤ t) (tm : t ≤ M) (ht : TraceCap t)
    (small : (t+4)*Tail i 2 < B i * (3*(M)+5*t+32)) :
    IsMulCommutative (GrothendieckRing C) := by
  apply (commutative_iff_multiplicity_free p).mpr
  intro b
  rw [vacuum_induction]
  by_contra! v
  have q : (4 : ℤ) ≤ (vacuum b : ℤ)^2 :=
    pow_le_pow_left₀ (by decide : (0:ℤ) ≤ 2) (by omega) 2
  have e := (W.repeated_tail h irr i b a v t tp tm ht).trans_lt small
  have np := h.mass_positive
  have bi := (Int.natCast_nonneg (coeff i ρ))
  have d := mul_le_mul_of_nonneg_left q (show 0 ≤ B i*((M)+t+8) by dsimp only; positivity)
  linarith only [d,e]

def nonliftMass (y : I) : ℤ :=
  ∑ j ∈ univ.filter (fun j : L => ordinaryMass y j.rep.1 = 0),
    if 2 ≤ coeff j y then (coeff j y : ℤ)^2 else 0

theorem row_choice : ∃ i : L, A i = 0 ∧ 0 < B i ∧ Tail i 2 ≤ B i * nonliftMass ρ := by
  obtain ⟨i,a,e⟩ : ∃ i ∈ P, ∀ j ∈ P, coeff j ρ = 1 → coeff i ρ = 1 := by
    by_cases lift : ∃ i ∈ P, coeff i ρ = 1
    · obtain ⟨i,hi,eq⟩ := lift
      exact ⟨i,hi,fun _ _ _ => eq⟩
    obtain ⟨i,hi⟩ : (P).Nonempty := by
      by_contra none
      have q := W.pure_lower h
      rw [← sum_filter,not_nonempty_iff_eq_empty.mp none,sum_empty] at q
      exact (mul_pos (by decide : (0:ℤ) < 2) h.mass_positive).not_ge q
    exact ⟨i,hi,fun j hj eq => False.elim (lift ⟨j,hj,eq⟩)⟩
  have ai := (mem_filter.mp a).2
  have bi : 0 < B i := by
    apply lt_of_le_of_ne (Int.natCast_nonneg _)
    intro zero
    apply W.nz i
    rw [show D i = _ from decomp h p i,ai,show B i = 0 from zero.symm]
    simp
  refine ⟨i,ai,bi,?_⟩
  unfold nonliftMass
  rw [mul_sum]
  apply sum_le_sum
  intro j hj
  have q : R i j ≤ coeff i ρ * coeff j ρ := Nat.sub_le _ _
  by_cases r2 : 2 ≤ R i j
  · have ge : 2 ≤ coeff j ρ := by
      by_contra! lt
      rcases (show coeff j ρ = 0 ∨ coeff j ρ = 1 by omega) with h0|h1
      · rw [h0,mul_zero] at q;omega
      rw [e j hj h1,h1] at q
      omega
    rw [ite_eq_left r2,ite_eq_left ge,sq,← mul_assoc]
    apply mul_le_mul_of_nonneg_right _ (Int.natCast_nonneg _)
    dsimp only
    exact_mod_cast q
  rw [ite_eq_right r2,zero_mul]
  apply mul_nonneg bi.le
  split <;> positivity

theorem nonlift_lower (irr : ¬ IsWeaklyIntegralFusion (C:=C) ℂ)
    (bad : ¬ IsMulCommutative (GrothendieckRing C))
    (t : ℤ) (tp : 0 ≤ t) (tm : t ≤ M) (ht : TraceCap t) :
    3*((M)+4) ≤ (nonliftMass ρ - 5)*(t+4) := by
  obtain ⟨i,a,bi,q⟩ := W.row_choice h
  have e := le_of_not_gt (mt (W.commutative_of_weighted_tail h irr i a t tp tm ht) bad)
  have l := e.trans (mul_le_mul_of_nonneg_left q (by omega))
  apply le_of_mul_le_mul_left _ bi
  linear_combination l

omit h W [Fintype (SimpleClass (Center C))] in
theorem cube_test {mass d t : ℤ} (mp : 0 < mass) (dp : 10 ≤ d)
    (tm : t < mass) (bound : t*(t+3)^2 < mass^2) (gap : 3*(mass+4) ≤ (d-5)*(t+4)) :
    27*(mass+4) < (d-3)^3 := by
  by_contra! le
  have e : (t+2)^3 < (mass+4)^2 := by nlinarith only [bound,tm,mp]
  have q : (d-3)*(d-5) ≤ 3*(mass+4) := by
    have w : 0 ≤ (d-3)*(d-6)*(d-9) := by
      exact mul_nonneg (mul_nonneg (by omega) (by omega)) (by omega)
    linarith only [w,le]
  have z : 3*(mass+4) ≤ (d-3)*(t+2) := by
    apply le_of_mul_le_mul_left _ (show 0 < d-5 by omega)
    have m1 := mul_le_mul_of_nonneg_left gap (show 0 ≤ d-3 by omega)
    linear_combination m1 + 2*q
  have d0 : 0 < d-3 := by omega
  have v := pow_le_pow_left₀ (by positivity) z 3
  rw [mul_pow,mul_pow] at v
  have f := mul_lt_mul_of_pos_left e (pow_pos d0 3)
  have last := mul_le_mul_of_nonneg_right le (sq_nonneg (mass+4))
  linarith only [v,f,last]

theorem nonlift_cube (irr : ¬ IsWeaklyIntegralFusion (C:=C) ℂ)
    (bad : ¬ IsMulCommutative (GrothendieckRing C)) :
    27*((M)+4) < (nonliftMass ρ - 3)^3 := by
  have dp : 10 ≤ nonliftMass ρ := by
    by_contra! small
    exact bad (W.commutative_of_nonlift_mass h irr (show nonliftMass ρ ≤ 9 by omega))
  have mp := mul_pos (sq_pos_of_pos W.mp) h.mass_positive
  let U := (Ico 0 (M)).filter fun k : ℤ => k*(k+3)^2 < (M)^2
  have u0 : U.Nonempty :=
    ⟨0,mem_filter.mpr ⟨mem_Ico.mpr ⟨le_rfl,mp⟩,by rw [zero_mul]; exact sq_pos_of_pos mp⟩⟩
  let t := U.max' u0
  obtain ⟨h0,bt⟩ := mem_filter.mp (U.max'_mem u0)
  obtain ⟨tp,tm⟩ := mem_Ico.mp h0
  have cap : TraceCap t := fun k kp lt e =>
    le_max' U _ (mem_filter.mpr ⟨mem_Ico.mpr ⟨kp.le,lt⟩,e⟩)
  exact cube_test mp dp tm bt (W.nonlift_lower h irr bad t tp tm.le cap)

end Column
end Spectrum

open Spectrum

include h in
/-- If the nonlift mass grows too slowly relative to the discriminant,
the Grothendieck ring must be commutative. -/
theorem commutative_of_pure_cube (irr : ¬ IsWeaklyIntegralFusion (C:=C) ℂ)
    (small : N * (Column.nonliftMass ρ - 3)^3 ≤ 27*((κ : ℤ)^2+4*N)) :
    IsMulCommutative (GrothendieckRing C) := by
  obtain ⟨p,hs⟩ := h.spherical_and_pseudoUnitary_conjugate.1
  obtain ⟨m,km⟩ := h.mass_dvd_kappa irr
  obtain ⟨z,⟨W⟩⟩ := exists_column h hs irr (m:=m) (km.trans (mul_comm _ _))
  by_contra bad
  have e := mul_lt_mul_of_pos_left (W.nonlift_cube h irr bad) h.mass_positive
  rw [km] at small
  linarith only [small,e]

end CatLib.IsNearIntegralAt
