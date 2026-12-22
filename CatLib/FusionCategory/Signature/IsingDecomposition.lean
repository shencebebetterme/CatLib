/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-23 00:51:11 +08:00
-/
module

public import CatLib.FusionCategory.Signature.IsingFamily
public import Mathlib.Data.ZMod.QuotientGroup
public import Mathlib.Data.Finsupp.Basic

/-! # Direct sum of one cyclic group of order 32 and elementary involutions -/

@[expose] public section
noncomputable section
namespace CatLib.Signature
open Fermionic Witt
open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000
variable {x : ℕ → WittGroup ℂ}
local notation "J" => Witt.classOf Ising.model

namespace IsingFamily

def cyclic {A : Type*} [AddCommGroup A] {n : ℕ} {y : A} (e : n • y = 0) :
    ZMod n →+ A :=
  ZMod.lift n ⟨zmultiplesHom A y,by rw [zmultiplesHom_apply,natCast_zsmul,e]⟩

theorem cyclic_val {A : Type*} [AddCommGroup A] {n : ℕ} [NeZero n] {y : A} (e : n • y = 0)
    (a : ZMod n) : cyclic e a = a.val • y := by
  have z : ((a.val:ℤ) : ZMod n) = a := by simp
  conv => lhs; arg 2; rw [← z]
  rw [cyclic,ZMod.lift_coe]
  exact natCast_zsmul _ _

variable (h : IsingFamily x)
include h

theorem first : 32 • x 0 = 0 := by
  rw [← h.order 0,addOrderOf_nsmul_eq_zero]

theorem match_square (i : ℕ) : ∃ m : ℕ, 2 • (x (i+1) - m • x 0) = 0 := by
  obtain ⟨b,o,e⟩ := h.square 0
  obtain ⟨c,_,d⟩ := h.square (i+1)
  refine ⟨c*b^3,?_⟩
  rw [smul_sub,smul_comm 2,d,e,mul_smul,odd_inverse o,sub_self]

def offset (h : IsingFamily x) (i : ℕ) := (h.match_square i).choose

def involution (h : IsingFamily x) (i : ℕ) := x (i+1) - h.offset i • x 0

theorem twice (i : ℕ) : 2 • h.involution i = 0 := (h.match_square i).choose_spec

abbrev Coordinates := ZMod 32 × (ℕ →₀ ZMod 2)

def assemble (h : IsingFamily x) : Coordinates →+ WittGroup ℂ :=
  (cyclic h.first).coprod (Finsupp.liftAddHom fun i => cyclic (h.twice i))

theorem formula (a : ZMod 32) (f : ℕ →₀ ZMod 2) :
    h.assemble (a,f) = a.val • x 0 + ∑ i ∈ f.support, (f i).val • h.involution i := by
  change cyclic h.first a + (∑ i ∈ f.support, cyclic (h.twice i) (f i)) = _
  simp_rw [cyclic_val]

theorem injective : Function.Injective h.assemble := by
  apply (injective_iff_map_eq_zero _).mpr
  rintro ⟨a,f⟩ e
  rw [h.formula] at e
  have empty : f = 0 := by
    by_contra ne
    obtain ⟨i,hi⟩ := Finsupp.support_nonempty_iff.mpr ne
    obtain ⟨σ,p,q⟩ := h.test (i+1) (insert 0 (f.support.image Nat.succ))
    have z := q 0 (Finset.mem_insert_self _ _) (by omega)
    have u := congrArg (fp σ) e
    rw [map_add,map_nsmul,z,smul_zero,zero_add,map_sum,map_zero,Finset.sum_eq_single_of_mem i hi] at u
    · have v : f i = 1 := (by decide : ∀ y : ZMod 2, y ≠ 0 → y = 1) _ (Finsupp.mem_support_iff.mp hi)
      rw [involution,v,ZMod.val_one,one_smul,map_sub,map_nsmul,z,smul_zero,sub_zero] at u
      contradiction
    intro j hj d
    have w := q (j+1) (Finset.mem_insert_of_mem (Finset.mem_image_of_mem Nat.succ hj)) (by omega)
    rw [map_nsmul,involution,map_sub,w,map_nsmul,z,smul_zero,sub_zero,smul_zero]
  subst f
  simp at e
  have d := addOrderOf_dvd_of_nsmul_eq_zero e
  rw [h.order] at d
  have a0 := Nat.eq_zero_of_dvd_of_lt d a.val_lt
  exact Prod.ext ((ZMod.val_eq_zero a).mp a0) rfl

theorem range_eq : h.assemble.range = AddSubgroup.closure (Set.range x) := by
  let S := AddSubgroup.closure (Set.range x)
  have mem (i : ℕ) : x i ∈ S := AddSubgroup.subset_closure (Set.mem_range_self i)
  apply le_antisymm
  · rintro y ⟨⟨a,f⟩,rfl⟩
    rw [h.formula]
    refine S.add_mem (S.nsmul_mem (mem _) _) (S.sum_mem fun i _ => S.nsmul_mem ?_ _)
    exact S.sub_mem (mem _) (S.nsmul_mem (mem 0) _)
  have z : x 0 ∈ h.assemble.range := ⟨(1,0),by simp [h.formula,show (1:ZMod 32).val = 1 by decide]⟩
  rw [AddSubgroup.closure_le]
  rintro _ ⟨i,rfl⟩
  cases i with
  | zero => exact z
  | succ i =>
    have d : h.involution i ∈ h.assemble.range := by
      refine ⟨(0,Finsupp.single i 1),?_⟩
      simp [h.formula,ZMod.val_one]
    exact (sub_add_cancel (x (i+1)) (h.offset i • x 0)) ▸
      h.assemble.range.add_mem d (h.assemble.range.nsmul_mem z (h.offset i))

/-- Corollary 6.8. The forward map is given by the displayed adjusted generators. -/
def decomposition (h : IsingFamily x) : Coordinates ≃+ AddSubgroup.closure (Set.range x) :=
  (AddMonoidHom.ofInjective h.injective).trans (AddEquiv.addSubgroupCongr h.range_eq)

end IsingFamily
end CatLib.Signature
