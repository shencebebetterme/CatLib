/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-24 06:59:03 +08:00
-/
module

public import CatLib.FusionCategory.NearIntegral.Spectrum.PureDefect
public import CatLib.FusionCategory.NearIntegral.RepeatedRatio
public import CatLib.FusionCategory.NearIntegral.Squarefree
public import CatLib.FusionCategory.NearIntegral.Spectrum.LiftTest

/-! # Bounds on repeated vacuum constituents from a pure row -/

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

theorem repeated_mass (irr : ¬ IsWeaklyIntegralFusion (C:=C) ℂ)
    (b : L) (v : 1 < vacuum b) : 2 * (vacuum b : ℤ) ≤ A b := by
  have w := h.repeated_weight irr b v
  have q := h.repeated_dimension p W.hs irr b v
  rw [decomp h p b,h.pivotal_global,h.pivotal_quadratic] at q
  have eq : (κ : ℤ) * A b = 2 * N * B b := by
    apply Int.cast_injective (α:=ℂ)
    dsimp only
    push_cast at q ⊢
    linear_combination q
  have pos : (0:ℤ) < κ := W.k.symm ▸ mul_pos W.mp h.mass_positive
  apply le_of_mul_le_mul_left _ pos
  linear_combination 2*w - eq

theorem pure_weight (i b : L) (a : A i = 0) :
    B i * A b ≤ ∑ j ∈ univ.filter (fun j : L => A j = 0), Fus i b j * B j := by
  rw [← neg_neg (B i * A b),← W.pure_product h i b a,← sum_neg_distrib,sum_filter]
  obtain ⟨π,s⟩ := W.signed
  apply sum_le_sum
  intro j _
  change -(Fus i b j * (m*A j - B j)) ≤ _
  rcases (ordinary_nonneg (ρ:=ρ) j).eq_or_lt with q|q
  · rw [ite_eq_left q.symm,← q,mul_zero,zero_sub,mul_neg,neg_neg]
  rw [ite_eq_right q.ne',(W.pair_of_pos h j _ (s j) q).2]
  exact neg_nonpos.mpr (mul_nonneg (Int.natCast_nonneg _) (Int.natCast_nonneg _))

omit h W in
def remaining (ρ : I) (z i j : L) : ℕ :=
  coeff i ρ * coeff j ρ - (fusionMultiplicity ℂ z.rep i.rep j.rep + if i = j then 1 else 0)

theorem remaining_eq (i j : L) (a : A i = 0) :
    (remaining ρ z i j : ℤ) = ∑ b ∈ (univ.erase (u)).erase z,
      (vacuum b : ℤ) * Fus i b j := by
  have t := W.pure_residual h i j a
  unfold remaining
  rw [← t,Nat.add_sub_cancel]
  push_cast
  rfl

local notation "R" => remaining ρ z
local notation "V" => fun t : ℕ => (univ.filter fun b : L => t ≤ vacuum b)
local notation "P" => (univ.filter fun j : L => A j = 0)

theorem remaining_tail (i j : L) (a : A i = 0) (t : ℕ) (ht : 2 ≤ t) :
    (∑ b ∈ V t, (vacuum b : ℤ) * Fus i b j) ≤
      if t ≤ R i j then (R i j : ℤ) else 0 := by
  have sub : (V t) ⊆ (univ.erase (u)).erase z := by
    intro b hb
    have e := (mem_filter.mp hb).2
    refine mem_erase.mpr ⟨?_,mem_erase.mpr ⟨?_,mem_univ _⟩⟩
    · rintro rfl
      have u1 := W.vacuum_one
      omega
    · rintro rfl
      have u1 := vacuum_unit (C:=C)
      omega
  have q : (∑ b ∈ V t, (vacuum b : ℤ) * Fus i b j) ≤ R i j := by
    rw [W.remaining_eq h i j a]
    exact sum_le_sum_of_subset_of_nonneg sub fun _ _ _ => by dsimp only; positivity
  split
  · exact q
  rename_i small
  apply le_of_eq
  apply sum_eq_zero
  intro b hb
  by_cases e : Fus i b j = 0
  · rw [e,mul_zero]
  have l := single_le_sum (f:=fun b : L => (vacuum b : ℤ) * Fus i b j)
    (fun _ _ => by dsimp only; positivity) hb
  have pos : 1 ≤ Fus i b j := by dsimp only at e ⊢; omega
  have le := (le_mul_of_one_le_right (Int.natCast_nonneg (vacuum b)) pos).trans (l.trans q)
  exact False.elim (small ((mem_filter.mp hb).2.trans (by exact_mod_cast le)))

/-- Every pure row gives simultaneous bounds for the multiplicity tails of
the induced unit. Only entries of the residual row at least t can contribute. -/
theorem tail_bound (irr : ¬ IsWeaklyIntegralFusion (C:=C) ℂ)
    (i : L) (a : A i = 0) (t : ℕ) (ht : 2 ≤ t) :
    2 * B i * (∑ b ∈ V t, (vacuum b : ℤ)^2) ≤
      ∑ j ∈ P, (if t ≤ R i j then (R i j : ℤ) else 0) * B j := by
  calc
    _ ≤ ∑ b ∈ V t, ∑ j ∈ P, (vacuum b : ℤ) * Fus i b j * B j := by
      rw [mul_sum]
      apply sum_le_sum
      intro b hb
      have v : 1 < vacuum b := ht.trans (mem_filter.mp hb).2
      have w := (mul_le_mul_of_nonneg_left (W.repeated_mass h irr b v)
        (Int.natCast_nonneg (coeff i ρ))).trans (W.pure_weight h i b a)
      have e := mul_le_mul_of_nonneg_left w (Int.natCast_nonneg (vacuum b))
      simp only [mul_sum,← mul_assoc] at e
      refine le_trans (le_of_eq ?_) e
      ring
    _ ≤ _ := by
      rw [sum_comm]
      apply sum_le_sum
      intro j _
      rw [← sum_mul]
      exact mul_le_mul_of_nonneg_right (W.remaining_tail h i j a t ht) (Int.natCast_nonneg _)

omit W in
theorem product_restriction (i b : L) (bi : 0 < coeff i ρ) (bb : 0 < coeff b ρ)
    (y : I) (hy : y ≠ ρ) :
    ∃ j : L, 0 < Fus i b j ∧ coeff j y ≠ 0 := by
  have w : 0 < Module.finrank ℂ (y.rep ⟶ (Center.forget C).obj (i.rep ⊗ b.rep)) := by
    change 0 < Module.finrank ℂ (y.rep ⟶ (tensorRight b.rep.1).obj i.rep.1)
    rw [hom_finrank_image ℂ (tensorRight b.rep.1)]
    apply lt_of_lt_of_le _ (single_le_sum (fun _ _ => Nat.zero_le _) (mem_univ ρ))
    apply Nat.mul_pos bi
    change 0 < Module.finrank ℂ (y.rep ⟶ (tensorLeft ρ.rep).obj b.rep.1)
    rw [hom_finrank_image ℂ (tensorLeft ρ.rep)]
    apply lt_of_lt_of_le _ (single_le_sum (fun _ _ => Nat.zero_le _) (mem_univ ρ))
    apply Nat.mul_pos bb
    have yy := fusionFPDim_rep_pos ℂ y
    rw [← h.square_multiplicity hy] at yy
    change 0 < fusionMultiplicity ℂ ρ.rep ρ.rep y.rep
    exact_mod_cast yy
  rw [hom_finrank_image ℂ (Center.forget C)] at w
  obtain ⟨j,_,t⟩ := (sum_pos_iff_of_nonneg (fun _ _ => Nat.zero_le _)).mp w
  exact ⟨j,Int.natCast_pos.mpr (Nat.pos_of_mul_pos_right t),(Nat.pos_of_mul_pos_left t).ne'⟩

theorem partner_coeff (j : L) (e : B j = m * A j) (y : I) (hy : y ≠ ρ)
    (cy : coeff j y ≠ 0) : ∃ l : L, coeff l ρ = 0 ∧ coeff l y ≠ 0 := by
  obtain ⟨l,bl,⟨iso⟩⟩ := (W.partner_iff h j).mp e
  obtain ⟨k,⟨u'⟩,ak,_⟩ := W.ordinary_product h l bl
  have jk : j = k := by
    simpa only [SimpleClass.of_rep] using SimpleClass.of_eq_iff.mpr ⟨iso.symm ≪≫ u'⟩
  have eq : A j = A l := jk.symm ▸ ak
  have le (w : I) : coeff l w ≤ coeff j w := by
    change _ ≤ Module.finrank ℂ (w.rep ⟶ (Center.forget C).obj j.rep)
    rw [← (Linear.homCongr ℂ (Iso.refl w.rep) ((Center.forget C).mapIso iso)).finrank_eq]
    change _ ≤ Module.finrank ℂ (w.rep ⟶ (tensorRight l.rep.1).obj z.rep.1)
    rw [hom_finrank_image ℂ (tensorRight l.rep.1)]
    refine le_trans ?_ (single_le_sum (fun _ _ => Nat.zero_le _)
      (mem_univ (fusionUnitClass (C:=C) ℂ)))
    change _ ≤ vacuum z * Module.finrank ℂ (w.rep ⟶ (fusionUnitClass (C:=C) ℂ).rep ⊗ l.rep.1)
    rw [W.vacuum_one,one_mul]
    exact le_of_eq (Linear.homCongr ℂ (Iso.refl w.rep)
      (whiskerRightIso (fusionUnitClassRepIso ℂ) l.rep.1 ≪≫ λ_ _).symm).finrank_eq
  refine ⟨l,by dsimp only at bl; exact_mod_cast bl,?_⟩
  intro ny
  apply eq.not_gt
  apply sum_lt_sum
  · intro w _
    exact mul_le_mul_of_nonneg_right (Int.ofNat_le.mpr (le w)) (Int.natCast_nonneg _)
  refine ⟨y,mem_erase.mpr ⟨hy,mem_univ _⟩,?_⟩
  have d := fusionFPDim_rep_pos ℂ y
  rw [h.fusion_natural hy] at d
  apply mul_lt_mul_of_pos_right _ (by exact_mod_cast d)
  apply Int.ofNat_lt.mpr
  change coeff l y < coeff j y
  rw [ny]
  exact Nat.pos_of_ne_zero cy

theorem strict_weight (irr : ¬ IsWeaklyIntegralFusion (C:=C) ℂ)
    (bad : ¬ IsMulCommutative (GrothendieckRing C))
    (i b : L) (a : A i = 0) (v : 1 < vacuum b) :
    B i * A b < ∑ j ∈ P, Fus i b j * B j := by
  have miss := mt h.commutative_of_central_lifts bad
  obtain ⟨y,miss⟩ := not_forall.mp miss
  obtain ⟨hy,miss⟩ := not_imp.mp miss
  have bi : 0 < coeff i ρ := Nat.pos_of_ne_zero fun e => W.nz i (by
    rw [show D i = _ from decomp h p i,a,show B i = 0 by dsimp only; simp [e]]
    simp)
  obtain ⟨j,fj,cj⟩ := product_restriction h i b bi (h.repeated_contains irr b v) y hy
  have aj := positive_mass h hy cj
  obtain ⟨π,s⟩ := W.signed
  have pos (l : L) (al : 0 < A l) : 0 ≤ m*A l - B l :=
    (W.pair_of_pos h l _ (s l) al).2.symm ▸ Int.natCast_nonneg _
  have gap : 0 < m*A j - B j := by
    apply lt_of_le_of_ne (pos j aj)
    intro e
    exact miss ((has_lift_iff h irr y hy).mpr
      (W.partner_coeff h j (sub_eq_zero.mp e.symm).symm y hy cj))
  rw [← neg_neg (B i * A b),← W.pure_product h i b a,← sum_neg_distrib,sum_filter]
  apply sum_lt_sum
  · intro l _
    change -(Fus i b l * (m*A l - B l)) ≤ _
    rcases (ordinary_nonneg (ρ:=ρ) l).eq_or_lt with q|q
    · rw [ite_eq_left q.symm,← q,mul_zero,zero_sub,mul_neg,neg_neg]
    rw [ite_eq_right q.ne']
    exact neg_nonpos.mpr (mul_nonneg (Int.natCast_nonneg _) (pos l q))
  exact ⟨j,mem_univ _,by rw [ite_eq_right aj.ne']; exact neg_neg_of_pos (mul_pos fj gap)⟩

theorem strict_tail (irr : ¬ IsWeaklyIntegralFusion (C:=C) ℂ)
    (bad : ¬ IsMulCommutative (GrothendieckRing C))
    (i : L) (a : A i = 0) (t : ℕ) (ht : 2 ≤ t) :
    (∑ b ∈ V t, (vacuum b : ℤ) * (2 * B i * vacuum b + 1)) ≤
      ∑ j ∈ P, (if t ≤ R i j then (R i j : ℤ) else 0) * B j := by
  calc
    _ ≤ ∑ b ∈ V t, ∑ j ∈ P, (vacuum b : ℤ) * Fus i b j * B j := by
      apply sum_le_sum
      intro b hb
      have v : 1 < vacuum b := ht.trans (mem_filter.mp hb).2
      have w := (mul_le_mul_of_nonneg_left (W.repeated_mass h irr b v)
        (Int.natCast_nonneg (coeff i ρ))).trans_lt (W.strict_weight h irr bad i b a v)
      rw [mul_left_comm] at w
      have e := mul_le_mul_of_nonneg_left (Int.add_one_le_of_lt w) (Int.natCast_nonneg (vacuum b))
      simpa only [mul_sum,← mul_assoc] using e
    _ ≤ _ := by
      rw [sum_comm]
      apply sum_le_sum
      intro j _
      rw [← sum_mul]
      exact mul_le_mul_of_nonneg_right (W.remaining_tail h i j a t ht) (Int.natCast_nonneg _)

theorem commutative_of_tail (irr : ¬ IsWeaklyIntegralFusion (C:=C) ℂ)
    (i : L) (a : A i = 0)
    (small : (∑ j ∈ P, (if 2 ≤ R i j then (R i j : ℤ) else 0) * B j) < 8 * B i + 2) :
    IsMulCommutative (GrothendieckRing C) := by
  by_contra bad
  apply bad
  refine (commutative_iff_multiplicity_free p).mpr fun b => ?_
  rw [vacuum_induction]
  by_contra! v
  have e := (W.strict_tail h irr bad i a 2 le_rfl).trans_lt small
  have w := (single_le_sum (f:=fun b : L => (vacuum b : ℤ) * (2 * B i * vacuum b + 1))
    (fun _ _ => by dsimp only; positivity)
    (mem_filter.mpr ⟨mem_univ b,show 2 ≤ vacuum b from v⟩)).trans_lt e
  have q : (2 : ℤ) ≤ vacuum b := by exact_mod_cast (show 2 ≤ vacuum b from v)
  have f := mul_le_mul q (add_le_add_left
    (mul_le_mul_of_nonneg_left q (show 0 ≤ 2 * B i by dsimp only; positivity)) 1)
      (by dsimp only; positivity) (Int.natCast_nonneg _)
  linarith

theorem commutative_of_nonlift_mass (irr : ¬ IsWeaklyIntegralFusion (C:=C) ℂ)
    (small : (∑ j ∈ P, if 2 ≤ coeff j ρ then B j ^ 2 else 0) ≤ 9) :
    IsMulCommutative (GrothendieckRing C) := by
  by_cases lift : ∃ i ∈ P, coeff i ρ = 1
  · obtain ⟨i,hi,e⟩ := lift
    apply W.commutative_of_tail h irr i (mem_filter.mp hi).2
    have q : B i = 1 := by dsimp only; rw [e]; rfl
    rw [q]
    refine lt_of_le_of_lt (le_trans (sum_le_sum ?_) small) (by norm_num)
    intro j _
    have le : R i j ≤ coeff j ρ := by unfold remaining; rw [e,one_mul]; omega
    by_cases ge : 2 ≤ R i j
    · rw [ite_eq_left ge,ite_eq_left (ge.trans le),sq]
      exact mul_le_mul_of_nonneg_right (Int.ofNat_le.mpr le) (Int.natCast_nonneg _)
    rw [ite_eq_right ge,zero_mul]
    split <;> positivity
  obtain ⟨i,hi⟩ : (P).Nonempty := by
    by_contra none
    have e := W.pure_lower h
    rw [← sum_filter,not_nonempty_iff_eq_empty.mp none,sum_empty] at e
    exact (mul_pos (by decide : (0:ℤ) < 2) h.mass_positive).not_ge e
  have a := (mem_filter.mp hi).2
  apply W.commutative_of_tail h irr i a
  have t : (∑ j ∈ P, B j ^ 2) ≤ 9 := by
    refine le_trans (le_of_eq (sum_congr rfl ?_)) small
    intro j hj
    have ne : coeff j ρ ≠ 1 := fun eq => lift ⟨j,hj,eq⟩
    by_cases ge : 2 ≤ coeff j ρ
    · rw [ite_eq_left ge]
    rw [ite_eq_right ge,show B j = 0 by dsimp only; omega,zero_pow (by decide)]
  have eq : ∑ j ∈ P, (if i = j then (1 : ℤ) else 0) * B j = B i := by
    rw [sum_eq_single_of_mem i hi]
    · rw [ite_eq_left rfl,one_mul]
    intro j _ ne
    rw [ite_eq_right ne.symm,zero_mul]
  have le : (∑ j ∈ P, (if 2 ≤ R i j then (R i j : ℤ) else 0) * B j) + B i ≤
      B i * (∑ j ∈ P, B j^2) := by
    conv_lhs => rhs; rw [← eq]
    rw [← sum_add_distrib,mul_sum]
    apply sum_le_sum
    intro j _
    rw [← add_mul,sq,← mul_assoc]
    apply mul_le_mul_of_nonneg_right _ (Int.natCast_nonneg _)
    have r0 := W.pure_residual h i j a
    have w : R i j + (if i = j then 1 else 0) ≤ coeff i ρ * coeff j ρ := by
      unfold remaining
      omega
    have v : (R i j : ℤ) + (if i = j then 1 else 0) ≤ B i * B j := by
      dsimp only
      exact_mod_cast w
    split
    · exact v
    omega
  have f := le.trans (mul_le_mul_of_nonneg_left t (Int.natCast_nonneg _))
  linarith only [f]

end Column
end Spectrum

include h in
/-- The global dimension is irrational. If the pure central simples
restricting to more than one copy of ρ have total squared multiplicity at
most nine, then the fusion ring is commutative. -/
theorem commutative_of_small_pure_tail (irr : ¬ IsWeaklyIntegralFusion (C:=C) ℂ)
    (small : (∑ j ∈ univ.filter (fun j : L => ordinaryMass ρ j.rep.1 = 0),
      if 2 ≤ coeff j ρ then (coeff j ρ : ℤ)^2 else 0) ≤ 9) :
    IsMulCommutative (GrothendieckRing C) := by
  obtain ⟨p,hs⟩ := h.spherical_and_pseudoUnitary_conjugate.1
  obtain ⟨m,km⟩ := h.mass_dvd_kappa irr
  obtain ⟨z,⟨W⟩⟩ := Spectrum.exists_column h hs irr (m:=m) (km.trans (mul_comm _ _))
  exact W.commutative_of_nonlift_mass h irr small

end CatLib.IsNearIntegralAt
