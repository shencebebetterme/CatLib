/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-22 22:23:59 +08:00
-/
module

public import CatLib.NumberTheory.CyclotomicIntegerNorm
public import CatLib.NumberTheory.CyclotomicProjection
public import CatLib.NumberTheory.RealCyclotomicIntersection

/-! # Integral projections at an even cyclotomic conductor -/

@[expose] public section
noncomputable section
namespace CatLib.CyclotomicProjection
open IntermediateField
open scoped IntermediateField

/-- At a conductor divisible by four the involution sending a primitive root
to its negative splits every integer into integral even and odd parts. -/
theorem even_conductor {m : ℕ} (pos : 0 < m) (even : 2 ∣ m) :
    ∃ τ : ℂ ≃ₐ[ℚ] ℂ, ∀ x ∈ indicatorValueField ℂ (2*m), IsIntegral ℤ x →
      τ (τ x) = x ∧ IsIntegral ℤ ((x - τ x)/2) ∧ (x + τ x)/2 ∈ indicatorValueField ℂ m := by
  have co : Nat.Coprime m (m+1) := Nat.coprime_self_add_right.mpr (by simp)
  have cop := (co.of_dvd_left even).mul_left co
  obtain ⟨τ,pow⟩ := power_automorphism (by positivity) cop
  let : NeZero (2*m) := ⟨by positivity⟩
  obtain ⟨ζ,root⟩ := HasEnoughRootsOfUnity.exists_isPrimitiveRoot ℂ (2*m)
  have neg : τ ζ = -ζ := by
    rw [pow _ root.pow_eq_one,pow_succ,
      (root.pow (by positivity) (show 2*m = m*2 by omega)).eq_neg_one_of_two_right,neg_one_mul]
  let K := indicatorValueField ℂ m
  have sq : ζ^2 ∈ K := subset_adjoin ℚ _ (show (ζ^2)^m = 1 by rw [← pow_mul,root.pow_eq_one])
  refine ⟨τ,fun x mem int => ?_⟩
  rw [indicatorValueField_eq_adjoin_root root] at mem
  have h := (mem_cyclotomicRing_iff_isIntegral root mem).mpr int
  suffices ∃ a ∈ K, ∃ b ∈ K, IsIntegral ℤ a ∧ IsIntegral ℤ b ∧
      x = a + ζ*b ∧ τ x = a - ζ*b ∧ τ (τ x) = x by
    obtain ⟨a,ha,b,_,_,ib,hx,ht,hh⟩ := this
    refine ⟨hh,?_,?_⟩
    · rw [show (x-τ x)/2 = ζ*b by linear_combination (hx-ht)/2]
      exact (root.isIntegral (by positivity)).mul ib
    · rw [show (x+τ x)/2 = a by linear_combination (hx+ht)/2]
      exact ha
  clear mem int
  induction h using Algebra.adjoin_induction with
  | mem x hx =>
    obtain rfl : x = ζ := hx
    exact ⟨0,K.zero_mem,1,K.one_mem,isIntegral_zero,isIntegral_one,by simp,by simp [neg],by simp [neg]⟩
  | algebraMap i =>
    exact ⟨i,K.intCast_mem i,0,K.zero_mem,isIntegral_intCast _,isIntegral_zero,by simp,by simp,by simp⟩
  | add x y _ _ p q =>
    obtain ⟨a,ha,b,hb,ia,ib,ex,tx,xx⟩ := p
    obtain ⟨c,hc,d,hd,ic,id,ey,ty,yy⟩ := q
    exact ⟨a+c,K.add_mem ha hc,b+d,K.add_mem hb hd,ia.add ic,ib.add id,
      by rw [ex,ey];ring,by rw [map_add,tx,ty];ring,by rw [map_add,map_add,xx,yy]⟩
  | mul x y _ _ p q =>
    obtain ⟨a,ha,b,hb,ia,ib,ex,tx,xx⟩ := p
    obtain ⟨c,hc,d,hd,ic,id,ey,ty,yy⟩ := q
    exact ⟨a*c+ζ^2*b*d,K.add_mem (K.mul_mem ha hc) (K.mul_mem (K.mul_mem sq hb) hd),
      a*d+b*c,K.add_mem (K.mul_mem ha hd) (K.mul_mem hb hc),
      (ia.mul ic).add ((((root.isIntegral (by positivity)).pow 2).mul ib).mul id),
      (ia.mul id).add (ib.mul ic),by rw [ex,ey];ring,by rw [map_mul,tx,ty];ring,
      by rw [map_mul,map_mul,xx,yy]⟩

end CatLib.CyclotomicProjection
