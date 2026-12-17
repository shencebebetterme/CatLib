/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-15 22:39:39 +08:00
-/
module

public import CatLib.FusionCategory.Frobenius.PairGeneration

/-! # Peripheral representatives up to pure conjugacy on three strands

After moving a disk to the first two positions, its conjugacy class
under the pure subgroup depends only on the remaining endpoint.
-/

@[expose] public section
noncomputable section
namespace CatLib.Frobenius.External.Three
open ArtinBraid ColoredBraid Disk Disk.Intervals Sphere BraidPadding
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 850000

private theorem move_pair (t : GroupOn 3) :
    ∃ k h : GroupOn 3, endpointPerm 3 k = 1 ∧ (h = 1 ∨ h = a ∨ h = b*a) ∧
      t * b^2 * t⁻¹ = k * (h * b^2 * h⁻¹) * k⁻¹ := by
  let p := endpointPerm 3
  have pa : p a = Equiv.swap 1 2 := by rw [a,show p = endpointPerm 3 from rfl,endpointPerm,lift_generator]; rfl
  have pb : p b = Equiv.swap 0 1 := by rw [b,show p = endpointPerm 3 from rfl,endpointPerm,lift_generator]; rfl
  obtain ⟨h,hh,e⟩ : ∃ h : GroupOn 3, (h = 1 ∨ h = a ∨ h = b*a) ∧ p t 2 = p h 2 := by
    rcases (show p t 2 = 0 ∨ p t 2 = 1 ∨ p t 2 = 2 by simp only [Fin.ext_iff]; omega) with z|z|z
    · exact ⟨b*a,.inr (.inr rfl),by rw [map_mul,pb,pa,z]; rfl⟩
    · exact ⟨a,.inr (.inl rfl),by rw [pa,z]; rfl⟩
    · exact ⟨1,.inl rfl,by rw [map_one]; exact z⟩
  have fix : (p h)⁻¹ (p t 2) = 2 := by rw [e]; exact (p h).symm_apply_apply _
  rcases perm_two ((p h)⁻¹ * p t) fix with r|r
  · refine ⟨t*h⁻¹,h,?_,hh,by group⟩
    change p (t*h⁻¹) = 1
    rw [map_mul,map_inv,inv_mul_eq_one.mp r,mul_inv_cancel]
  · refine ⟨t*b⁻¹*h⁻¹,h,?_,hh,?_⟩
    · change p (t*b⁻¹*h⁻¹) = 1
      rw [← pb] at r
      rw [map_mul,map_mul,map_inv,map_inv,inv_mul_eq_iff_eq_mul.mp r,
        mul_inv_cancel_right,mul_inv_cancel]
    · simp only [pow_two]; group

theorem pure_pair (s : GroupOn 3) :
    ∃ k : GroupOn 3, endpointPerm 3 k = 1 ∧
      (s*a^2*s⁻¹ = k*a^2*k⁻¹ ∨ s*a^2*s⁻¹ = k*b^2*k⁻¹ ∨
        s*a^2*s⁻¹ = k*(b⁻¹*a^2*b)*k⁻¹) := by
  have ab : (b*a)*b*(b*a)⁻¹ = a := by rw [← braid,mul_assoc a b a,mul_inv_cancel_right]
  have sq : (b*a)*b^2*(b*a)⁻¹ = a^2 := by rw [← conj_pow,ab]
  obtain ⟨k,h,hk,hh,u⟩ := move_pair (s*(b*a))
  have e : s*a^2*s⁻¹ = k*(h*b^2*h⁻¹)*k⁻¹ := by
    rw [← u,← sq]; group
  refine ⟨k,hk,?_⟩
  rcases hh with rfl|rfl|rfl
  · right; left; simpa using e
  · right; right
    have c : a*b*a⁻¹ = b⁻¹*a*b := by
      apply mul_left_cancel (a := b)
      rw [← mul_assoc,← mul_assoc,← braid,mul_inv_cancel_right,mul_assoc b⁻¹,
        mul_inv_cancel_left]
    rw [← conj_pow (a := a),c,show (b⁻¹*a*b)^2 = b⁻¹*a^2*b by simp only [pow_two]; group] at e
    exact e
  · left; rwa [sq] at e

end CatLib.Frobenius.External.Three
