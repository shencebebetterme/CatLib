/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-18 22:39:33 +08:00
-/
module

public import CatLib.FusionCategory.Frobenius.FourTwistCauchy
public import CatLib.FusionCategory.FusionCategoryIntegrality
public import CatLib.FusionCategory.Sphericalization.PerronConjugate

/-! # Parity of the second moment in weakly integral categories

For integral weights the second moment is congruent to the square of
the first modulo two. Thus a nontrivial self-dual simple forces the
global dimension to be divisible by two. This eliminates the remaining
positive sign in the four-twist test for weakly integral categories.
-/

@[expose] public section
noncomputable section
namespace CatLib.Frobenius.Tower
open CategoryTheory MonoidalCategory FusionCenter
open scoped Classical
attribute [local instance] centerRigid
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000

private theorem moment_parity {J : Type*} (w z : J → ℂ) (int : ∀ j, ∃ n : ℤ, w j = n)
    (roots : ∀ j, IsIntegral ℤ (z j)) (S : Finset J) :
    IsIntegral ℤ (((∑ j ∈ S, w j * z j) ^ 2 - ∑ j ∈ S, w j * z j ^ 2) / 2) := by
  induction S using Finset.induction_on with
  | empty => simp; exact isIntegral_zero
  | @insert i S h ih =>
    have sum : IsIntegral ℤ (∑ j ∈ S, w j * z j) := by
      apply IsIntegral.sum
      intro j _
      obtain ⟨m,e⟩ := int j
      rw [e]
      exact (isIntegral_intCast m).mul (roots j)
    obtain ⟨n,e⟩ := int i
    obtain ⟨r,hr⟩ := Int.even_mul_pred_self n
    have eq : (n:ℂ) * ((n:ℂ)-1) = r + (r:ℂ) := by exact_mod_cast hr
    rw [Finset.sum_insert h,Finset.sum_insert h,e]
    convert (ih.add (((isIntegral_intCast n).mul (roots i)).mul sum)).add
      ((isIntegral_intCast r).mul ((roots i).pow 2)) using 1
    linear_combination (z i ^ 2 / 2) * eq

variable {C : Type*} [Category* C] [FusionCategory ℂ C] [Fintype (SimpleClass C)]
    (p : PivotalStructure C) (hs : p.IsSpherical)
local notation "D" => (∑ i : SimpleClass C, pivotalDimension ℂ p (SimpleClass.rep i) ^ 2)

include hs in
theorem integral_pivotal_integer (int : IsIntegralFusion (C := C) ℂ) (X : C) :
    ∃ n : ℤ, pivotalDimension ℂ p X = n := by
  have simple (j : SimpleClass C) : ∃ n : ℤ, pivotalDimension ℂ p j.rep = n := by
    have pu := IntrinsicSphericalization.pseudoUnitary_of_weaklyIntegral int.isWeaklyIntegral
    have eq := squaredNorm_eq_fpDim_sq pu (X := j.rep) (p.iso.app j.rep)
    obtain ⟨n,en⟩ := int j.rep
    rw [squaredNorm_eq_pivotal_sq p hs,en,Complex.ofReal_intCast] at eq
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp eq with pos | neg
    · exact ⟨n,pos⟩
    · exact ⟨-n,by rw [Int.cast_neg,neg]⟩
  choose m val using simple
  refine ⟨∑ j : SimpleClass C, (Module.finrank ℂ (j.rep ⟶ X) : ℤ) * m j,?_⟩
  simp only [pivotalDimension_sum_simples ℂ p X,val,Int.cast_sum,Int.cast_mul,Int.cast_natCast]

include hs in
theorem weak_global_nat (weak : IsWeaklyIntegralFusion (C := C) ℂ) :
    ∃ m : ℕ, D = (m : ℂ) ∧ fusionGlobalFPDim (C := C) ℂ = (m : ℝ) := by
  obtain ⟨s,h⟩ := IntrinsicSphericalization.pseudoUnitary_of_weaklyIntegral weak
  rw [intrinsic_eq_spherical s p hs] at h
  obtain ⟨m,hm⟩ := weak
  have pos : 0 ≤ m := by
    have a := (fusionGlobalFPDim_pos (C := C)).le
    rw [hm] at a
    exact_mod_cast a
  lift m to ℕ using pos
  simp only [Int.cast_natCast] at hm
  exact ⟨m,by rw [h,hm,Complex.ofReal_natCast],hm⟩

variable [IsFusionCategory ℂ (Center C)] [Fintype (SimpleClass (Center C))]

include hs in
theorem half_global_of_selfDual (weak : IsWeaklyIntegralFusion (C := C) ℂ)
    (i : SimpleClass C) (unit : i ≠ fusionUnitClass ℂ) (e : i.rep ≅ i.repᘁ) :
    IsIntegral ℤ (D / 2) := by
  obtain ⟨m,hm,fp⟩ := weak_global_nat p hs weak
  rcases Nat.even_or_odd m with even | odd
  · obtain ⟨r,hr⟩ := even
    rw [hm,hr,Nat.cast_add,← two_mul,mul_div_cancel_left₀ _ (two_ne_zero : (2:ℂ) ≠ 0)]
    exact isIntegral_natCast _
  have int := isIntegralFusion_of_odd_globalFPDim ℂ (C := C)
    (n := (m : ℤ)) (by exact_mod_cast odd) (by simpa using fp)
  have h := induction_moments p hs i unit
  let w (b : SimpleClass (Center C)) := (restrictionCoeff ℂ (Center.forget C) i b : ℂ) *
    pivotalDimension ℂ p b.rep.1
  have value (b) : ∃ n : ℤ, w b = n := by
    obtain ⟨m,v⟩ := integral_pivotal_integer p hs int b.rep.1
    exact ⟨(restrictionCoeff ℂ (Center.forget C) i b : ℤ)*m,by simp [w,v]⟩
  have k := moment_parity w _ value h.integral Finset.univ
  unfold w at k
  rw [h.first,h.second] at k
  rcases secondIndicator_selfDual p i.rep e with pos|neg
  · simpa only [pos,zero_pow (by decide : 2 ≠ 0),zero_sub,mul_one,neg_div,neg_neg] using k.neg
  · simpa only [neg,zero_pow (by decide : 2 ≠ 0),zero_sub,mul_neg_one,neg_neg] using k

theorem FourTest.product {i : SimpleClass C} (h : FourTest p hs i)
    (weak : IsWeaklyIntegralFusion (C := C) ℂ)
    (unit : i ≠ fusionUnitClass ℂ) (e : i.rep ≅ i.repᘁ)
    {a b c t : ℂ} (ha : a ∈ spectrum p hs i) (hb : b ∈ spectrum p hs i)
    (hc : c ∈ spectrum p hs i) (ht : t ∈ spectrum p hs i)
    (cover : ∀ z ∈ spectrum p hs i, z = a ∨ z = b ∨ z = c ∨ z = t) :
    a*b*c*t = -1 := by
  obtain ⟨m,hm,_⟩ := weak_global_nat p hs weak
  obtain ⟨_,miss,bound⟩ := h _ ha _ hb _ hc _ ht cover
  rcases bound m hm with neg|⟨pos,_⟩
  · exact neg
  have two : 2 ∈ (orderOf (-(a*b*c*t))).primeFactors := by
    rw [pos,orderOf_neg_one, (CharP.ringChar_zero_iff_CharZero (R := ℂ)).mpr inferInstance]
    rw [Nat.mem_primeFactors]
    norm_num
  exact ((miss 2 two).2 (by simpa using half_global_of_selfDual p hs weak i unit e)).elim

end CatLib.Frobenius.Tower
