/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-22 11:45:29 +08:00
-/
module

public import CatLib.GroupTheory.PrimeProduct.Scale
import Mathlib.Tactic.LinearCombination

/-! # The maximal normal abelian subgroup and the affine action -/

@[expose] public section
noncomputable section
namespace CatLib.PrimeProduct.Frame
open scoped Classical IsMulCommutative
set_option backward.isDefEq.respectTransparency false
variable {p q : ℕ} [hq : Fact q.Prime] {G : Type} [Group G]
variable (D : Frame p q G)

def projection : G →* D.K := MonoidHom.mk' D.tail (fun x y => (D.parts x y).2)

@[simp] theorem projection_k (x : D.K) : D.projection x = x := by
  change D.tail x = x
  simpa using (D.read 0 x).2

@[simp] theorem projection_r (i : ZMod q) : D.projection (D.r i) = 1 := by
  change D.tail _ = 1
  simpa using (D.read i 1).2

theorem onto : Function.Surjective D.projection := fun x => ⟨x,D.projection_k x⟩

theorem projection_iff (x : G) : D.projection x = 1 ↔ x ∈ D.R := by
  constructor
  · intro e
    have h : D.r (D.shift x) = x := by simpa [show D.tail x = 1 from e] using D.write x
    exact h ▸ D.mem _
  intro h
  obtain ⟨i,rfl⟩ := D.casesR h
  exact D.projection_r i

theorem scale_proj (x : G) : D.scale (D.projection x) = D.scale x := by
  have t := congrArg D.scale (D.write x)
  rw [map_mul,D.scale_r,one_mul] at t
  exact t

theorem ext {x y : G} (s : D.shift x = D.shift y) (t : D.projection x = D.projection y) :
    x = y := (D.write x).symm.trans (by rw [s,show D.tail x = D.tail y from t,D.write])

variable [hp : Fact p.Prime]

theorem nontrivial_scale : ∃ u : D.K, D.scale u ≠ 1 := by
  by_contra! bad
  apply D.nonab
  refine ⟨⟨fun x y => D.ext ?_ ?_⟩⟩
  · have h (g : G) : D.scale g = 1 := (D.scale_proj g).symm.trans (bad _)
    rw [(D.parts _ _).1,(D.parts _ _).1,h,h,Units.val_one,one_mul,one_mul,add_comm]
  rw [map_mul,map_mul,mul_comm]

def slopes : D.K →* (ZMod q)ˣ := D.scale.comp D.K.subtype

theorem faithful : Function.Injective D.slopes := by
  apply (injective_iff_map_eq_one _).mpr
  intro u h
  by_contra ne
  obtain ⟨x,hx⟩ := D.nontrivial_scale
  obtain ⟨i,e⟩ := mem_powers_of_prime_card D.ck ne (g' := x)
  change u^i = x at e
  apply hx
  change D.slopes x = 1
  rw [← e,map_pow,h,one_pow]

theorem scale_iff (x : G) : D.scale x = 1 ↔ x ∈ D.R := by
  rw [← D.projection_iff,← D.faithful.eq_iff,map_one]
  exact (D.scale_proj x).symm.congr_left

theorem affine_ext {x y : G} (s : D.shift x = D.shift y) (e : D.scale x = D.scale y) : x = y :=
  D.ext s (D.faithful ((D.scale_proj _).trans (e.trans (D.scale_proj _).symm)))

theorem maximal (U : Subgroup G) (normal : U.Normal) (comm : IsMulCommutative U) : U ≤ D.R := by
  intro x hx
  let y := D.r 1 * x * (D.r 1)⁻¹
  have hy : y ∈ U := normal.conj_mem _ hx _
  have c : x * y = y * x := congrArg Subtype.val (mul_comm (⟨x,hx⟩ : U) ⟨y,hy⟩)
  have e := congrArg D.shift c
  have sy : D.scale y = D.scale x := by simp [y]
  have neg : (D.r 1)⁻¹ = D.r (-1) := inv_eq_of_mul_eq_one_right (by rw [← D.add]; simp)
  have dy : D.shift y = 1 + D.shift x - (D.scale x).val := by
    unfold y
    rw [neg,(D.parts _ _).1,(D.parts _ _).1]
    simp [sub_eq_add_neg]
  rw [(D.parts x y).1,(D.parts y x).1,sy,dy] at e
  apply (D.scale_iff x).mp
  apply Units.ext
  change (D.scale x).val = 1
  apply sub_eq_zero.mp
  apply sq_eq_zero_iff.mp
  linear_combination -e

end CatLib.PrimeProduct.Frame