/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-15 22:27:27 +08:00
-/
module

public import CatLib.FusionCategory.Frobenius.RepeatedColor
public import CatLib.FusionCategory.Frobenius.CollisionTree

/-! # Three-strand actions with finite peripheral orders

Every disk twist on three strands is trivial, central, or conjugate
to the square of a fixed half twist. For the full braid group, use
the triangle generators (ab)⁻¹ and aba.
-/

@[expose] public section
noncomputable section
namespace CatLib.Frobenius.External.Three
open ArtinBraid ColoredBraid Disk Disk.Intervals Sphere BraidPadding
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 850000

theorem generate_all (K : Subgroup (GroupOn 3)) (ha : a ∈ K) (hb : b ∈ K) : ⊤ ≤ K := by
  have gen : Subgroup.closure (Set.range (generator 3)) = ⊤ := by
    rw [generator,PresentedGroup.closure_range_of]
  rw [← gen,Subgroup.closure_le]
  rintro _ ⟨i,rfl⟩
  rcases (show i = ⟨0,by decide⟩ ∨ i = ⟨1,by decide⟩ by simp only [Fin.ext_iff]; omega) with rfl|rfl
  · exact hb
  exact ha

theorem braid : a*b*a = b*a*b := by
  let i : Fin (3-1) := ⟨0,by decide⟩
  let j : Fin (3-1) := ⟨1,by decide⟩
  have h := PresentedGroup.mk_eq_mk_of_mul_inv_mem (rels := {r | Relation 3 r})
    (x := FreeGroup.of i * FreeGroup.of j * FreeGroup.of i)
    (y := FreeGroup.of j * FreeGroup.of i * FreeGroup.of j)
    (Relation.adjacent i j rfl)
  simpa only [a,b,generator,PresentedGroup.of,map_mul] using h.symm

theorem cube_full : (a*b)^3 = fullTwist 3 := by
  rw [← central_square]
  calc
    _ = a * (b*a*b) * a * b := by simp only [pow_succ,pow_zero,one_mul,mul_assoc]
    _ = _ := by rw [← braid]; simp only [pow_two,mul_assoc]

theorem half_full : (a*b*a)^2 = fullTwist 3 := by
  rw [pow_two,← cube_full]
  calc
    _ = (a*b*a)*(b*a*b) := by rw [braid]
    _ = _ := by simp only [pow_succ,pow_zero,one_mul,mul_assoc]

theorem disk_cases {g : GroupOn 3} (hg : DiskTwist g) :
    g = 1 ∨ g = fullTwist 3 ∨ ∃ t, g = t * a^2 * t⁻¹ := by
  obtain ⟨m,t,hm,rfl⟩ := disk_collision hg
  rcases (show m = 0 ∨ m = 1 ∨ m = 2 ∨ m = 3 by omega) with rfl|rfl|rfl|rfl
  · left
    change t * 1 * t⁻¹ = _
    rw [mul_one,mul_inv_cancel]
  · left; rw [twist_one,mul_one,mul_inv_cancel]
  · right; right; rw [twist_two]; exact ⟨t,rfl⟩
  · right; left
    rw [Nat.sub_self,full_interval,← (full_central t).eq,mul_inv_cancel_right]

variable {H : Type*} [Group H]

theorem action (U V : H) (h : U*V*U = V*U*V) :
    ∃ f : GroupOn 3 →* H, f a = U ∧ f b = V := by
  let g : Fin (3-1) → H := ![V,U]
  have near (i j : Fin (3-1)) (e : j.val = i.val+1) : g i * g j * g i = g j * g i * g j := by
    rw [show i = ⟨0,by decide⟩ by simp only [Fin.ext_iff]; omega,show j = ⟨1,by decide⟩ by simp only [Fin.ext_iff]; omega]
    exact h.symm
  exact ⟨lift g (fun _ _ far => by omega) near,lift_generator _ _ _ _,lift_generator _ _ _ _⟩

theorem disk_order (f : GroupOn 3 →* H) {r : ℕ}
    (e : f (fullTwist 3) = 1) (p : f a ^ (2*r) = 1) {g : GroupOn 3} (hg : DiskTwist g) :
    f g ^ r = 1 := by
  obtain ⟨m,t,hm,rfl⟩ := disk_collision hg
  rw [map_mul,map_mul,map_inv,conj_pow]
  suffices f (twist (strand 3) (3-m) m) ^ r = 1 by rw [this,mul_one,mul_inv_cancel]
  rcases (show m = 0 ∨ m = 1 ∨ m = 2 ∨ m = 3 by omega) with rfl|rfl|rfl|rfl
  · change f 1 ^ r = 1
    rw [map_one,one_pow]
  · rw [twist_one,map_one,one_pow]
  · rw [twist_two,map_pow,← pow_mul]
    exact p
  · rw [Nat.sub_self,full_interval,e,one_pow]

theorem full_action (X Y : H) (x : X^3 = 1) (y : Y^2 = 1) :
    ∃ f : GroupOn 3 →* H, f ((a*b)⁻¹) = X ∧ f (a*b*a) = Y ∧
      f a = X*Y ∧ f (fullTwist 3) = 1 := by
  let U := X*Y
  let V := U⁻¹*X⁻¹
  have uv : U*V = X⁻¹ := mul_inv_cancel_left _ _
  have uvu : U*V*U = Y := by rw [uv]; exact inv_mul_cancel_left _ _
  have vuv : V*U*V = Y := by
    rw [mul_assoc,uv]
    change (X*Y)⁻¹ * X⁻¹ * X⁻¹ = _
    rw [mul_inv_rev, mul_assoc, mul_assoc, ← pow_two, ← pow_succ', inv_pow,x,inv_one,mul_one]
    exact inv_eq_of_mul_eq_one_right (by rwa [← pow_two])
  obtain ⟨f,u,v⟩ := action U V (uvu.trans vuv.symm)
  refine ⟨f,by rw [map_inv,map_mul,u,v,uv,inv_inv],by rw [map_mul,map_mul,u,v,uvu],u,?_⟩
  rw [← cube_full,map_pow,map_mul,u,v,uv,inv_pow,x,inv_one]

end CatLib.Frobenius.External.Three
