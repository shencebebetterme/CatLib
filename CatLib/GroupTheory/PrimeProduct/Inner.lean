/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-22 11:46:49 +08:00
-/
module

public import CatLib.GroupTheory.PrimeProduct.Translations
public import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-! # Detecting inner automorphisms at a single translation -/

@[expose] public section
noncomputable section
namespace CatLib.PrimeProduct.Frame
open scoped Classical IsMulCommutative
set_option backward.isDefEq.respectTransparency false
variable {p q : ℕ} [hq : Fact q.Prime] {G : Type} [Group G]
variable (D : Frame p q G)

variable [hp : Fact p.Prime]

theorem aut_r (f : MulAut G) : ∃ u : (ZMod q)ˣ, f (D.r 1) = D.r u.val := by
  have e : f (D.r 1) ∈ D.R := by
    rw [← D.scale_iff]
    apply Units.ext
    rw [← ZMod.pow_card (D.scale _).val,← Units.val_pow_eq_pow_val,← map_pow,← map_pow,D.pow,
      ZMod.natCast_self,mul_zero,D.zero,map_one,map_one]
  obtain ⟨i,h⟩ := D.casesR e
  have ne : i ≠ 0 := fun hi => one_ne_zero (D.inj (f.injective
    (h.trans (by rw [hi,D.zero,map_one]))))
  exact ⟨Units.mk0 i ne,h⟩

theorem same_scale (f : MulAut G) (x : G) : D.scale (f x) = D.scale x := by
  obtain ⟨u,e⟩ := D.aut_r f
  have c := congrArg f (D.conj x 1)
  rw [map_mul,map_mul,map_inv,e,D.conj,mul_one,D.dilates f e] at c
  apply Units.ext
  exact mul_right_cancel₀ u.ne_zero ((D.inj c).trans (mul_comm _ _))

theorem fixed (f : MulAut G) (fix : f (D.r 1) = D.r 1) :
    ∃ a, f = MulAut.conj (D.r a) := by
  obtain ⟨x,hx⟩ := D.nontrivial_scale
  have ne : 1 - (D.scale x).val ≠ 0 := sub_ne_zero.mpr fun e => hx (Units.ext e.symm)
  let a := D.shift (f x) / (1 - (D.scale x).val)
  let l := MulAut.conj (D.r a)
  have ex : f x = l x := by
    apply D.affine_ext
    · have m : (D.r a)⁻¹ = D.r (-a) := inv_eq_of_mul_eq_one_right (by rw [← D.add]; simp)
      change D.shift (f x) = D.shift (D.r a * x * (D.r a)⁻¹)
      rw [m,(D.parts _ _).1,(D.parts _ _).1]
      simp only [D.shift_r,D.shift_tail,map_mul,D.scale_r,one_mul,mul_zero,add_zero]
      unfold a
      field_simp
      ring
    rw [D.same_scale,D.same_scale]
  have hy (y : D.K) : f y = l y := by
    have z : x ≠ 1 := by rintro rfl; exact hx (map_one _)
    obtain ⟨n,h⟩ := mem_powers_of_prime_card D.ck z (g' := y)
    change x^n = y at h
    rw [← h,Subgroup.coe_pow,map_pow,map_pow,ex]
  refine ⟨a,MulEquiv.ext fun y => ?_⟩
  have hr (i : ZMod q) : f (D.r i) = l (D.r i) := by
    rw [D.dilates f fix,one_mul]
    exact (D.conj (D.r a) i).trans (by rw [D.scale_r,Units.val_one,one_mul]) |>.symm
  rw [← D.write y,map_mul,map_mul,hr,hy]

theorem inner (f : MulAut G) (h : IsConj (D.r 1) (f (D.r 1))) :
    ∃ x : G, f = MulAut.conj x := by
  obtain ⟨x,e⟩ := isConj_iff.mp h
  obtain ⟨a,u⟩ := D.fixed (MulAut.conj x⁻¹ * f) (by
    change x⁻¹ * f (D.r 1) * (x⁻¹)⁻¹ = _
    rw [← e]; group)
  refine ⟨x * D.r a,?_⟩
  rw [map_mul,← u,← mul_assoc,← map_mul,mul_inv_cancel,map_one,one_mul]

end CatLib.PrimeProduct.Frame