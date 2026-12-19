/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-19 15:13:59 +08:00
-/
module

public import CatLib.FusionCategory.Frobenius.PacketMotionBoundary

/-! # Exchanging the reference equation with one packet motion -/
@[expose] public section
noncomputable section
namespace CatLib.Frobenius.External.Chord.PacketTest
open Sphere Disk.Cuts Boundary AffineImage groupCohomology TwistQuotient Module
open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1100000

variable {S : Finset ℕ} {p q i : S}
    {W : Type} [AddCommGroup W] [Module ℂ W] (M : S → End ℂ W)
local notation "A" => active p q
local notation "Z" => deletedValues p q M
local notation "C" => testValues M (active p q)
local notation "N" => centered M i

theorem centered_row (i j : S) (x : W) :
    centered M i j x - x =
      if j = i then M i x - x else (M i x - x) - (M j x - x) := by
  by_cases h : j = i
  · simp [centered,h]
  simp only [centered,ite_eq_right h,LinearMap.add_apply,LinearMap.sub_apply,End.one_apply]
  abel

theorem centered_twice (i : S) : centered (centered M i) i = M := by
  funext j
  by_cases h : j = i
  · simp [centered,h]
  ext x
  simp only [centered,ite_eq_right h,↓reduceIte,LinearMap.add_apply,LinearMap.sub_apply,End.one_apply]
  abel

theorem centered_global (hi : i ∈ active p q) :
    testValues (centered M i) (active p q) = errorShift M p q i := by
  ext u
  constructor
  · rintro ⟨x,hx⟩
    have e := hx i hi
    rw [centered_row,ite_eq_left rfl] at e
    refine ⟨x,?_,e⟩
    change x ∈ rowFixed M ((active p q).erase i)
    apply rowFixed_mem.mpr
    intro j hj
    obtain ⟨ne,m⟩ := Finset.mem_erase.mp hj
    have t := hx j m
    rw [centered_row,ite_eq_right ne,e] at t
    exact sub_eq_self.mp t
  rintro ⟨x,hx,rfl⟩
  change x ∈ rowFixed M ((active p q).erase i) at hx
  refine ⟨x,fun j hj => ?_⟩
  rw [centered_row,LinearMap.sub_apply,End.one_apply]
  split
  · rfl
  next ne => rw [rowFixed_mem.mp hx j (Finset.mem_erase.mpr ⟨ne,hj⟩),sub_zero]

theorem deleted_iff {u : W} :
    u ∈ deletedValues p q M ↔ ∀ j ∈ active p q, ∃ x : W,
      ∀ k ∈ active p q, k ≠ j → M k x - x = u := by
  simp only [deletedValues,Submodule.mem_iInf]
  apply forall_congr'
  intro j
  apply forall_congr'
  intro _
  exact ⟨fun ⟨x,hx⟩ => ⟨x,fun k hk ne => hx k (Finset.mem_erase.mpr ⟨ne,hk⟩)⟩,
    fun ⟨x,hx⟩ => ⟨x,fun k hk => hx k (Finset.mem_erase.mp hk).2 (Finset.mem_erase.mp hk).1⟩⟩

theorem centered_deleted (hi : i ∈ active p q) {u x : W} (mem : u ∈ deletedValues p q M)
    (sol : ∀ k ∈ active p q, k ≠ i → M k x - x = u) :
    M i x - x - u ∈ deletedValues p q (centered M i) := by
  apply (deleted_iff _).mpr
  intro j hj
  by_cases e : j = i
  · subst j
    refine ⟨x,fun k hk ne => ?_⟩
    rw [centered_row,ite_eq_right ne,sol k hk ne]
  obtain ⟨y,hy⟩ := (deleted_iff M).mp mem j hj
  refine ⟨x-y,fun k hk ne => ?_⟩
  rw [centered_row,map_sub,sub_sub_sub_comm,hy i hi (Ne.symm e)]
  split
  · rfl
  next ki => rw [map_sub,sub_sub_sub_comm (M k x),sol k hk ki,hy k hk ne,sub_self,sub_zero]


end CatLib.Frobenius.External.Chord.PacketTest
