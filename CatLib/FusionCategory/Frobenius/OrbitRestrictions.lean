/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-18 22:15:16 +08:00
-/
module

public import CatLib.FusionCategory.Frobenius.OrbitMoments

/-! # Restrictions from the modular center on a terminal obstruction

Use the spherical class equation on *every* central simple. Even if a
restriction is reducible, its signed multiplicity vector must avoid
the integral relation lattice. Every label outside the exceptional set
must occur under several different twists.
-/

@[expose] public section
noncomputable section
namespace CatLib.Frobenius.Tower
open CategoryTheory MonoidalCategory FusionCenter
open scoped Classical
attribute [local instance] centerRigid
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1500000
variable {C : Type*} [Category* C] [FusionCategory ℂ C] [Fintype (SimpleClass C)]
local notation "I" => SimpleClass C
local notation "J" => SimpleClass (Center C)
local notation "d" => IntrinsicSphericalization.simpleDimension C
local notation "B" => restrictionCoeff ℂ (Center.forget C)

def signedRow (p : PivotalStructure C) (b : J) (i : I) : ℤ :=
  if pivotalDimension ℂ p i.rep = d i then B i b else -(B i b : ℤ)

theorem pivotal_square (p : PivotalStructure C) (hs : p.IsSpherical) (i : I) :
    pivotalDimension ℂ p i.rep ^ 2 = d i ^ 2 := by
  rw [← norm_eq C (simpleDoubleDualIso ℂ) i]
  exact (squaredNorm_eq_pivotal_sq p hs _).symm

theorem evaluate_signedRow (p : PivotalStructure C) (hs : p.IsSpherical) (b : J) :
    evaluate C (signedRow p b) = pivotalDimension ℂ p b.rep.1 := by
  rw [pivotalDimension_sum_simples]
  change ∑ i, (signedRow p b i : ℂ) * d i = ∑ i, (B i b : ℂ) * pivotalDimension ℂ p i.rep
  refine Finset.sum_congr rfl fun i _ => ?_
  unfold signedRow
  split
  next h => rw [h,Int.cast_natCast]
  next h =>
    rw [(sq_eq_sq_iff_eq_or_eq_neg.mp (pivotal_square p hs i)).resolve_left h]
    simp

variable (p : PivotalStructure C) (hs : p.IsSpherical)
  (s : ∀ i : SimpleClass C, i.rep ≅ (doubleDual C).obj i.rep) (x : SimpleClass C)

include hs in
theorem of_central_row (b : J) (h : signedRow p b ∈ relations C (bad C x)) :
    IsIntegral ℤ (categoricalDimOfIso ℂ s ^ 2 / squaredNormOfIso ℂ (s x)) := by
  have val := evaluate_relation C x h
  rw [evaluate_signedRow p hs] at val
  have nz : pivotalDimension ℂ p b.rep.1 ≠ 0 := by
    let := fusionCategory_center ℂ C
    rw [← centerDimension_eq_pivotalDimension p (ribbonCenterOfSpherical ℂ p hs)
      (centerBraidingTwist_induced p)]
    exact ribbonDimension_ne_zero _ b
  rw [intrinsic_eq_spherical s p hs,norm_eq C s x,← div_pow]
  apply IsIntegral.pow
  simpa only [div_mul_div_cancel₀ nz] using (sphericalClass_divisibility ℂ p hs b.rep).mul val

theorem meets_of_row (V : Set I) (b : J) (h : signedRow p b ∉ relations C V) :
    ∃ i ∈ V, B i b ≠ 0 := by
  by_contra! miss
  apply h
  have eq : signedRow p b = ∑ i : I, signedRow p b i • Pi.single i (1 : ℤ) := by
    ext i
    simp [Finset.sum_apply,Pi.single_apply,mul_ite]
  rw [eq]
  refine Submodule.sum_mem _ fun i _ => ?_
  by_cases hi : i ∈ V
  · simp [signedRow,miss i hi]
  exact Submodule.smul_mem _ _ (Submodule.subset_span (Or.inl ⟨i,hi,rfl⟩))

include s hs in
theorem outside_nonunit
    (fail : ¬ IsIntegral ℤ (categoricalDimOfIso ℂ s ^ 2 / squaredNormOfIso ℂ (s x)))
    (i : I) (hi : i ∉ bad C x) :
    ¬ IsIntegral ℤ (1 / pivotalDimension ℂ p i.rep) := by
  intro unit
  apply fail
  have a := unit.pow 2
  rw [div_pow,one_pow,pivotal_square p hs i] at a
  have b : IsIntegral ℤ (d i / d x) := not_not.mp hi
  have nz := pow_ne_zero 2 ((signed_weights C).nonzero i)
  have e := a.mul (b.pow 2)
  rw [div_pow,div_mul_div_cancel₀ nz] at e
  rw [norm_eq C s x]
  simpa only [← mul_div_assoc,mul_one] using
    ((IntrinsicSphericalization.intrinsicDimension_isIntegral s).pow 2).mul e

variable [IsFusionCategory ℂ (Center C)] [Fintype (SimpleClass (Center C))]

/-- The set of twist values in central induction, ignoring multiplicities. -/
def spectrum (p : PivotalStructure C) (hs : p.IsSpherical) (i : I) : Finset ℂ :=
  (Finset.univ.filter fun b : J => B i b ≠ 0).image (twistScalar ℂ (ribbonCenterOfSpherical ℂ p hs))

theorem spectrum_lower (i : I) (unit : i ≠ fusionUnitClass ℂ)
    (nonunit : ¬ IsIntegral ℤ (1 / pivotalDimension ℂ p i.rep)) :
    3 ≤ (spectrum p hs i).card ∧
    (Nonempty (i.rep ≅ i.repᘁ) → 4 ≤ (spectrum p hs i).card) := by
  let z := twistScalar ℂ (ribbonCenterOfSpherical ℂ p hs)
  let w (b : J) := (B i b : ℂ) * pivotalDimension ℂ p b.rep.1
  have h := induction_moments p hs i unit
  have mem (j : J) (hj : w j ≠ 0) : z j ∈ spectrum p hs i :=
    Finset.mem_image.mpr ⟨j,Finset.mem_filter.mpr ⟨Finset.mem_univ _,fun e => hj (by simp [w,e])⟩,rfl⟩
  have more := fun a b => h.exists_other a b nonunit (secondIndicator_simple p i.rep)
  let u := fusionUnitClass (C := Center C) ℂ
  obtain ⟨a,ha,_⟩ := more u u
  obtain ⟨b,hb,ba,_⟩ := more a a
  obtain ⟨c,hc,ca,cb⟩ := more a b
  refine ⟨Finset.two_lt_card.mpr ⟨_,mem a ha,_,mem b hb,_,mem c hc,ba.symm,ca.symm,cb.symm⟩,?_⟩
  rintro ⟨e⟩
  obtain ⟨j,hj,ja,jb,jc⟩ := h.exists_fourth a b c nonunit (secondIndicator_selfDual p i.rep e)
  exact Finset.three_lt_card.mpr ⟨_,mem a ha,_,mem b hb,_,mem c hc,_,mem j hj,
    ba.symm,ca.symm,ja.symm,cb.symm,jb.symm,jc.symm⟩

theorem unit_twist (b : J) (h : B (fusionUnitClass ℂ) b ≠ 0) :
    twistScalar ℂ (ribbonCenterOfSpherical ℂ p hs) b = 1 := by
  apply inducedUnitSupport_twist p _ (centerBraidingTwist_induced p)
  let F := (inductionAdjunction (C := C) ℂ).1
  have e := (Linear.homCongr ℂ (Iso.refl b.rep) (F.mapIso (fusionUnitClassRepIso ℂ))).finrank_eq
  rw [← adjoint_multiplicity ℂ (inductionAdjunction (C := C) ℂ).2] at h
  exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,e.symm.trans_ne h⟩

end CatLib.Frobenius.Tower
