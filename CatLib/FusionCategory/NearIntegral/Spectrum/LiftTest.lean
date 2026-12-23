/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-23 19:16:08 +08:00
-/
module

public import CatLib.FusionCategory.NearIntegral.Spectrum.Oriented
public import CatLib.FusionCategory.NearIntegral.Spectrum.Lifts

/-! # Detecting ordinary lifts from the central simples above each label -/

@[expose] public section
noncomputable section
namespace CatLib.IsNearIntegralAt
open CategoryTheory Limits MonoidalCategory FusionCenter FusionCenter.Restriction
open GrothendieckRing Finset
open scoped Classical
attribute [local instance] Abelian.hasFiniteBiproducts centerRigid fusionCategory_center
set_option synthInstance.maxHeartbeats 45000
set_option maxHeartbeats 420000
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


local notation "K" => fun i : L => traceValue N m (A i) (B i)
local notation "F" => fusionMultiplicity ℂ z.rep z.rep z.rep

local notation "J" => fun i : L => m*A i-B i
local notation "M" => m^2*N

include h


private theorem nonnegative (y : I) (hy : y ≠ ρ) (i : L) :
    0 ≤ J i * K i * (coeff i y : ℤ) := by
  by_cases e : coeff i y = 0
  · rw [e,Int.natCast_zero,mul_zero]
  obtain ⟨π,t⟩ := W.signed
  have w := W.pair_of_pos h i _ (t i) (positive_mass h hy e)
  rw [show J i = _ from w.2]
  exact mul_nonneg (mul_nonneg (Int.natCast_nonneg _) (W.trace_nonneg h i))
    (Int.natCast_nonneg _)

theorem lift_saturates (sat : (F : ℤ) = m^2) (y : I) (hy : y ≠ ρ)
    (l : L) (lift : coeff l ρ = 0) (present : coeff l y ≠ 0) :
    ∀ i : L, i ≠ l → J i * K i * (coeff i y : ℤ) = 0 := by
  have ap := positive_mass h hy present
  have bl : B l = 0 := by simp [lift]
  have ke : K l = M := by
    have e := (W.trace_eq h l ap).2
    rw [bl,mul_zero,zero_mul,add_zero,mul_zero,sub_zero] at e
    apply mul_right_cancel₀ (pow_ne_zero 2 ap.ne')
    linear_combination e
  have d : n y ≤ A l := by
    have mem := mem_erase.mpr ⟨hy,mem_univ _⟩
    have w : n y ≤ (coeff l y : ℤ) * n y :=
      le_mul_of_one_le_left (Int.natCast_nonneg _) (by omega)
    exact w.trans (single_le_sum (f:=fun i : I => (coeff l i : ℤ)*n i)
      (fun _ _ => mul_nonneg (Int.natCast_nonneg _) (Int.natCast_nonneg _)) mem)
  have mp := W.mp
  have np := h.mass_positive
  have low : m*(M)*n y ≤ J l * K l * (coeff l y : ℤ) := by
    change _ ≤ (m*A l-B l)*K l*(coeff l y : ℤ)
    rw [ke,bl,sub_zero,mul_right_comm m (M)]
    apply le_trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left d mp.le)
      (by positivity : 0 ≤ M))
    exact le_mul_of_one_le_right (by positivity) (by omega)
  have t := (W.oriented h sat y hy).1
  rw [← sum_erase_add _ _ (mem_univ l)] at t
  intro i ne
  exact le_antisymm ((single_le_sum (f:=fun i : L => J i * K i * (coeff i y : ℤ))
    (fun j _ => W.nonnegative h y hy j) (mem_erase.mpr ⟨ne,mem_univ _⟩)).trans
      (by linarith)) (W.nonnegative h y hy i)

/-- An ordinary simple that lacks a lift occurs in the restriction
of a central simple with strictly intermediate trace, and conversely. -/
theorem missing_iff (sat : (F : ℤ) = m^2) (y : I) (hy : y ≠ ρ) :
    (¬ ∃ l : L, coeff l ρ = 0 ∧ coeff l y ≠ 0) ↔
      ∃ i : L, coeff i y ≠ 0 ∧ 0 < K i ∧ K i < M := by
  constructor
  · intro no
    have w := fusionFPDim_rep_pos ℂ y
    rw [h.fusion_natural hy] at w
    have ny : 0 < n y := by dsimp only; exact_mod_cast w
    have np := h.mass_positive
    have mp := W.mp
    have q := (W.oriented h sat y hy).1
    obtain ⟨i,_,pos⟩ := (sum_pos_iff_of_nonneg (fun i _ => W.nonnegative h y hy i)).mp
      (q.trans_gt (by positivity))
    have e : coeff i y ≠ 0 := by intro ez; rw [ez,Int.natCast_zero,mul_zero] at pos; omega
    have a := positive_mass h hy e
    have k := W.trace_nonneg h i
    have kp : 0 < K i := k.lt_of_ne (by intro t; rw [← t,mul_zero,zero_mul] at pos; omega)
    refine ⟨i,e,kp,?_⟩
    obtain ⟨π,t⟩ := W.signed
    rcases W.trace_range h i _ (t i) with ⟨z1,_⟩|⟨_,kz|kl⟩
    · have b : B i ≠ 0 := by
        intro zero
        exact no ⟨i,by exact_mod_cast (show (coeff i ρ : ℤ) = 0 from zero),e⟩
      have c : B (π i) ≠ 0 := by
        rw [← (W.pair_of_pos h i _ (t i) a).2]
        intro zero
        change J i = 0 at zero
        rw [zero,zero_mul,zero_mul] at pos
        omega
      rw [weight_eq,weight_eq,ite_eq_right b,ite_eq_right c,add_zero] at z1
      exact False.elim (a.ne' (eq_zero_of_pow_eq_zero z1))
    · omega
    exact kl.1
  rintro ⟨i,e,kp,lt⟩ ⟨l,b,d⟩
  have a := positive_mass h hy e
  have eq := (W.trace_eq h i a).2
  have diff : B i ≠ 0 ∧ J i ≠ 0 := by
    have gap : 0 < ((M) - K i)*(A i)^2 := by
      exact mul_pos (sub_pos.mpr lt) (sq_pos_of_pos a)
    constructor
    · intro v
      rw [v] at eq
      nlinarith only [gap,eq]
    · intro v
      change m*A i-B i = 0 at v
      rw [v] at eq
      have z1 : m*A i-2*B i = -(m*A i) := by omega
      rw [z1,neg_sq] at eq
      nlinarith only [gap,eq]
  have ne : i ≠ l := by rintro rfl; exact diff.1 (by rw [show B i = (coeff i ρ : ℤ) from rfl,b,Int.natCast_zero])
  exact (mul_ne_zero (mul_ne_zero diff.2 kp.ne') (Int.natCast_ne_zero.mpr e))
    (W.lift_saturates h sat y hy l b d i ne)

omit W in
theorem has_lift_iff (irr : ¬ IsWeaklyIntegralFusion (C:=C) ℂ) (y : I) (hy : y ≠ ρ) :
    (∃ Z : Center C, Nonempty (y.rep ≅ Z.1)) ↔
      ∃ l : L, coeff l ρ = 0 ∧ coeff l y ≠ 0 := by
  constructor
  · rintro ⟨Z,⟨e⟩⟩
    let : Simple ((Center.forget C).obj Z) := Simple.of_iso e.symm
    let : Simple Z := (Center.forget C).simple_of_simple_obj Z
    let l := SimpleClass.of Z
    let a : l.rep.1 ≅ y.rep := (Center.forget C).mapIso (SimpleClass.repOfIso Z) ≪≫ e.symm
    have q (i : I) : coeff l i = if i = y then 1 else 0 :=
      (Linear.homCongr ℂ (Iso.refl _) a).finrank_eq.trans (simpleClass_hom_finrank ℂ i y)
    exact ⟨l,by rw [q,ite_eq_right hy.symm],by simp [q]⟩
  rintro ⟨l,b,e⟩
  let := (IsMultifusionCategory.semisimple (k:=ℂ) l.rep.1).simple_of_end_finrank_one ℂ
    (by simpa only [ite_true,eq_self] using ordinary_hom h irr l l b b)
  obtain ⟨f,nf⟩ := Module.finrank_pos_iff_exists_ne_zero.mp
    (show 0 < Module.finrank ℂ (y.rep ⟶ l.rep.1) from Nat.pos_of_ne_zero e)
  let := isIso_of_hom_simple nf
  exact ⟨l.rep,⟨asIso f⟩⟩

/-- For κ = N, liftability of each ordinary simple is detected exactly by
the absence of intermediate traces on its induction. -/
theorem lift_criterion (irr : ¬ IsWeaklyIntegralFusion (C:=C) ℂ) (one : m = 1)
    (y : I) (hy : y ≠ ρ) :
    (∃ Z : Center C, Nonempty (y.rep ≅ Z.1)) ↔
      ∀ i : L, coeff i y ≠ 0 → ¬ (0 < K i ∧ K i < N) := by
  have sat : (F : ℤ) = m^2 := by rw [(W.minimal h one).1,one]; simp
  have w := W.missing_iff h sat y hy
  rw [show m^2*N = N by rw [one,one_pow,one_mul]] at w
  rw [has_lift_iff h irr y hy]
  constructor
  · intro yes i e t
    exact w.mpr ⟨i,e,t⟩ yes
  intro no
  by_contra missing
  obtain ⟨i,e,t⟩ := w.mp missing
  exact no i e t

end Column
end Spectrum
end CatLib.IsNearIntegralAt
