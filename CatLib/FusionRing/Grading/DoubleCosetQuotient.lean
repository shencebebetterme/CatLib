/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-17 22:32:13 +08:00
-/
module

public import CatLib.FusionRing.Grading.DoubleCoset
public import Mathlib.GroupTheory.QuotientGroup.Basic

/-! # Group gradings and double-coset supports -/

@[expose] public section
noncomputable section
namespace CatLib.DoubleCosetGrading
open DoubleCosetSupport
variable {G ι A : Type*} [Group G] [Ring A] {B : BasedRingData ι A}
    (H : Subgroup G) (hu : B.IsUnital) (d : B.toPositiveBasis.Grading G)
local notation "q" => DoubleCoset.mk H H

theorem inv_degree {x y : G} (e : q x = q y) : q x⁻¹ = q y⁻¹ := by
  obtain ⟨u,hu,v,hv,rfl⟩ := DoubleCoset.eq.mp e
  exact DoubleCoset.eq.mpr ⟨v⁻¹,H.inv_mem hv,u⁻¹,H.inv_mem hu,by group⟩

/-- Coarsen a group grading to the partition by double cosets. -/
def coarsen (hu : B.IsUnital) (d : B.toPositiveBasis.Grading G) : DoubleCosetGrading B H where
  degree i := q (d.degree i)
  unit {i} hi := by
    obtain ⟨e,he⟩ := hu
    have id : i = e := by
      by_contra h
      exact hi (by rw [← he]; simp [Finsupp.single_eq_of_ne h])
    subst i
    have m := d.mul_degree e e e (by
      unfold PositiveBasis.coeff
      rw [he,one_mul,← he]
      simp)
    exact congrArg q (mul_left_cancel (show d.degree e * d.degree e = d.degree e * 1 by
      simpa using m.symm))
  dual {i} {g} e := by
    have dual : d.degree (B.dual i) = (d.degree i)⁻¹ := by
      obtain ⟨u,h⟩ := hu
      have m := d.mul_degree u u u (by
        unfold PositiveBasis.coeff
        rw [h,one_mul,← h]
        simp)
      have unit : d.degree u = 1 := mul_left_cancel
        (show d.degree u * d.degree u = d.degree u * 1 by simpa using m.symm)
      exact eq_inv_of_mul_eq_one_right ((d.mul_degree i (B.dual i) u
        ((B.coeff_dual_unit h i).trans_ne one_ne_zero)).symm.trans unit)
    rw [dual]
    exact inv_degree H e
  mul {i j l} c := ⟨_,_,rfl,rfl,congrArg q (d.mul_degree i j l c).symm⟩

theorem coarsen_faithful (surj : Function.Surjective d.degree) : (coarsen H hu d).Faithful := by
  constructor
  · intro a
    obtain ⟨i,e⟩ := surj a.out
    exact ⟨i,(congrArg q e).trans (DoubleCoset.out_eq' a)⟩
  rintro a b c ⟨x,y,rfl,rfl,rfl⟩
  obtain ⟨i,rfl⟩ := surj x
  obtain ⟨j,rfl⟩ := surj y
  have some_coeff : ∃ l, B.coeff i j l ≠ 0 := by
    by_contra! h
    apply B.basis_mul_ne_zero hu i j
    apply B.basis.repr.injective
    ext l
    exact (h l).trans (by simp)
  obtain ⟨l,hl⟩ := some_coeff
  exact ⟨i,j,l,rfl,rfl,congrArg q (d.mul_degree _ _ _ hl),hl⟩

variable {H} (γ : DoubleCosetGrading B H)
local notation "π" => QuotientGroup.mk' (Subgroup.normalClosure (H : Set G))

theorem quotient_eq {x y : G} (e : q x = q y) : π x = π y := by
  obtain ⟨u,hu,v,hv,rfl⟩ := DoubleCoset.eq.mp e
  have one {g : G} (hg : g ∈ H) : π g = 1 := QuotientGroup.eq_one_iff _ |>.mpr
    (Subgroup.subset_normalClosure hg)
  rw [map_mul, map_mul, one hu, one hv, one_mul, mul_one]

/-- Gelaki–Naidu, Remark 4.2. -/
def quotientGrading : B.toPositiveBasis.Grading (G ⧸ Subgroup.normalClosure (H : Set G)) where
  degree i := π (γ.degree i).out
  mul_degree i j l m := by
    obtain ⟨x,y,hx,hy,e⟩ := γ.mul m
    rw [quotient_eq ((DoubleCoset.out_eq' _).trans e.symm), map_mul,
      quotient_eq ((DoubleCoset.out_eq' _).trans hx.symm),
      quotient_eq ((DoubleCoset.out_eq' _).trans hy.symm)]

theorem quotient_surjective (surj : Function.Surjective γ.degree) :
    Function.Surjective γ.quotientGrading.degree := by
  intro a
  obtain ⟨x,rfl⟩ := QuotientGroup.mk'_surjective (Subgroup.normalClosure (H : Set G)) a
  obtain ⟨i,e⟩ := surj (q x)
  exact ⟨i,quotient_eq ((DoubleCoset.out_eq' _).trans e)⟩

end CatLib.DoubleCosetGrading
