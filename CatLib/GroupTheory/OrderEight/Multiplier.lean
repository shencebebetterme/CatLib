/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-22 12:22:35 +08:00
-/
module

public import CatLib.GroupTheory.OrderEight.Presentation
public import CatLib.GroupTheory.OrderEight.Normalize

/-! # Scalar multipliers of generalized quaternion and even dihedral groups -/

@[expose] public section
noncomputable section
namespace CatLib.ScalarCocycle
open ExtensionH2
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000
variable {G A : Type} [Group G] [CommGroup A] {j : scalarCocycles G A}
local notation "E" => Crossed (law j)
local notation "p" => Crossed.proj (law j)

theorem commute_lifts (x y : E) (eq : p x * p y = p y * p x)
    (sym : j.val (p x) (p y) = j.val (p y) (p x)) : Commute x y := by
  apply Crossed.ext _ eq
  change x.left * y.left * j.val (p x) (p y) = y.left * x.left * j.val (p y) (p x)
  rw [sym,mul_comm x.left]

theorem split_lifts (f : G →* E) (h : ∀ g, p (f g) = g) : classes G A j = 1 := by
  apply (classes_one_iff j).mpr
  refine ⟨fun g => (f g).left⁻¹,fun a b => ?_⟩
  have e : (f (a*b)).left = (f a).left * (f b).left * j.val (p (f a)) (p (f b)) :=
    congrArg Crossed.left (map_mul f a b)
  rw [h,h] at e
  dsimp only
  rw [e,mul_inv,mul_inv,mul_comm _ (j.val a b)⁻¹,mul_inv_cancel_left]

variable [RootableBy A ℕ] {n : ℕ} [NeZero n]

open QuaternionGroup in
/-- Every scalar multiplier on a generalized quaternion group splits. -/
theorem quaternion : Subsingleton (ScalarH2 (QuaternionGroup n) A) := by
  suffices ∀ j : scalarCocycles (QuaternionGroup n) A,
      classes (QuaternionGroup n) A j = 1 by
    refine ⟨fun x y => ?_⟩
    obtain ⟨j,rfl⟩ := classes_surjective x
    obtain ⟨l,rfl⟩ := classes_surjective y
    exact (this j).trans (this l).symm
  intro j
  let U : Crossed (law j) := ⟨1,a 1⟩
  let X : Crossed (law j) := ⟨1,xa 0⟩
  have e : (xa 0 : QuaternionGroup n)*a 1*(xa 0)⁻¹ = (a 1)⁻¹ := by
    rw [mul_inv_eq_iff_eq_mul,eq_inv_mul_iff_mul_eq]
    simp
  have s : (xa 0 : QuaternionGroup n)^2 = (a 1)^n := by rw [xa_sq,a_one_pow]
  have c (V : Crossed (law j)) (v : Crossed.proj (law j) V = a 1) : Commute X (V^n) := by
    suffices Commute X (X^2) → Commute X (V^n) from this ((Commute.refl X).pow_right _)
    intro d
    have m : Crossed.proj (law j) (V^n) = Crossed.proj (law j) (X^2) := by
      rw [map_pow,v,map_pow,← s]; rfl
    have z : V^n * (X^2)⁻¹ ∈ Subgroup.center (Crossed (law j)) := by
      apply (hasAction_one_iff _).mp (Crossed.hasAction (law j))
      rw [GroupExtension.range_inl_eq_ker_rightHom]
      change Crossed.proj (law j) _ = 1
      rw [map_mul,map_inv,m,mul_inv_cancel]
    have q : Commute X (V^n * (X^2)⁻¹) := Subgroup.mem_center_iff.mp z _
    simpa only [inv_mul_cancel_right] using q.mul_right d
  obtain ⟨V,Y,v,y,r,t,b⟩ := lift_pair _ (Crossed.hasAction (law j)) (U := U) (X := X) e n n s c
  change Crossed.proj (law j) V = a 1 at v
  change Crossed.proj (law j) Y = xa 0 at y
  apply split_lifts (InversionPair.quaternion r t b)
  rintro (i|i)
  · change Crossed.proj (law j) (V^i.val) = a i
    rw [map_pow,v,a_one_pow,ZMod.natCast_zmod_val]
  · change Crossed.proj (law j) (Y*V^i.val) = xa i
    rw [map_mul,map_pow,v,y,a_one_pow,ZMod.natCast_zmod_val,xa_mul_a,zero_add]

open DihedralGroup in
/-- One commuting reflection and half-turn detect all scalar multipliers. -/
theorem dihedral (j : scalarCocycles (DihedralGroup (2*n)) A) :
    classes _ _ j = 1 ↔ j.val (sr 0) (r n) = j.val (r n) (sr 0) := by
  have e : (sr 0 : DihedralGroup (2*n))*r 1*(sr 0)⁻¹ = (r 1)⁻¹ := by
    rw [mul_inv_eq_iff_eq_mul,eq_inv_mul_iff_mul_eq]
    simp
  have s : (sr 0 : DihedralGroup (2*n))^2 = (r 1)^0 := by simp [sq]
  have q : (sr 0 : DihedralGroup (2*n))*r n = r n*sr 0 := by
    rw [sr_mul_r,r_mul_sr,zero_add,zero_sub,sr.injEq,eq_neg_iff_add_eq_zero]
    simpa only [Nat.cast_mul,Nat.cast_ofNat,two_mul,Nat.cast_add] using (ZMod.natCast_self (2*n))
  constructor
  · intro h
    obtain ⟨f,hf⟩ := (classes_one_iff j).mp h
    apply mul_right_cancel (b := f (sr 0*r n))
    rw [hf,q,hf,mul_comm]
  intro sym
  let U : Crossed (law j) := ⟨1,r 1⟩
  let X : Crossed (law j) := ⟨1,sr 0⟩
  have c (V : Crossed (law j)) (v : Crossed.proj (law j) V = r 1) : Commute X (V^n) := by
    have a : Crossed.proj (law j) (V^n) = r n := by rw [map_pow,v,r_pow,one_mul]
    apply commute_lifts
    · rw [a]; exact q
    · rw [a]; exact sym
  obtain ⟨V,Y,v,y,d,t,b⟩ := lift_pair _ (Crossed.hasAction (law j)) (U := U) (X := X) e n 0 s c
  change Crossed.proj (law j) V = r 1 at v
  change Crossed.proj (law j) Y = sr 0 at y
  rw [pow_zero] at t
  apply split_lifts (InversionPair.dihedral d t b)
  rintro (i|i)
  · change Crossed.proj (law j) (V^i.val) = r i
    rw [map_pow,v,r_pow,one_mul,ZMod.natCast_zmod_val]
  · change Crossed.proj (law j) (Y*V^i.val) = sr i
    rw [map_mul,map_pow,v,y,r_pow,one_mul,ZMod.natCast_zmod_val,sr_mul_r,zero_add]

end CatLib.ScalarCocycle