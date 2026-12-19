/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-19 15:24:45 +08:00
-/
module

public import CatLib.FusionCategory.Frobenius.PacketPortable

/-! # Simultaneous realization of displacements with one free row -/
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

def pairedRows (p q : S) (J : Finset S) : Submodule ℂ W :=
  rowFixed M (active p q \ J) ⊓
    ⨅ k ∈ active p q, (portable M p q k).comap (M k - 1)

theorem paired_iff {J : Finset S} {x : W} :
    x ∈ pairedRows M p q J ↔ (∀ k ∈ active p q, k ∉ J → M k x - x = 0) ∧
      ∀ k ∈ active p q, M k x - x ∈ portable M p q k := by
  simp only [pairedRows,Submodule.mem_inf,Submodule.mem_iInf,Submodule.mem_comap,
    rowFixed_mem,Finset.mem_sdiff,LinearMap.sub_apply,End.one_apply,and_imp]

theorem paired_kernel (hi : i ∈ active p q) (J : Finset S) (out : i ∉ J) :
    pairedRows M p q (insert i J) ⊓ LinearMap.ker (M i - 1) = pairedRows M p q J := by
  ext x
  simp only [Submodule.mem_inf,paired_iff,LinearMap.mem_ker,LinearMap.sub_apply,
    End.one_apply,Finset.mem_insert,not_or]
  constructor
  · rintro ⟨⟨f,h⟩,e⟩
    refine ⟨fun k hk out => ?_,h⟩
    by_cases ki : k = i
    · rwa [ki]
    exact f k hk ⟨ki,out⟩
  rintro ⟨f,h⟩
  refine ⟨⟨fun k hk out => f k hk out.2,h⟩,?_⟩
  exact f i hi out

theorem paired_image (hi : i ∈ active p q) {J : Finset S} (sub : J ⊆ active p q)
    (out : i ∉ J) (ne : J.Nonempty) :
    (pairedRows M p q (insert i J)).map (M i - 1) = portable M p q i := by
  apply le_antisymm
  · rintro _ ⟨x,h,rfl⟩
    exact ((paired_iff M).mp h).2 i hi
  intro v hv
  obtain ⟨j,hj⟩ := ne
  have ji : j ≠ i := fun e => out (e ▸ hj)
  obtain ⟨x,rfl,off⟩ := (portable_iff M).mp hv j (sub hj) ji
  refine ⟨x,(paired_iff M).mpr ⟨?_,?_⟩,rfl⟩
  · intro k hk h
    exact off k hk (fun e => h (e ▸ Finset.mem_insert_self _ _))
      (fun e => h (e ▸ Finset.mem_insert_of_mem hj))
  intro k hk
  by_cases a : k = i
  · rwa [a]
  by_cases b : k = j
  · rw [b]
    exact transport_portable M hi (sub hj) ji hv off
  rw [off k hk a b]
  exact Submodule.zero_mem _

theorem paired_singleton (_hi : i ∈ active p q) :
    pairedRows M p q {i} = rowFixed M ((active p q).erase i) := by
  ext x
  rw [paired_iff,rowFixed_mem]
  simp only [Finset.mem_singleton,Finset.mem_erase]
  constructor
  · exact fun h k hk => h.1 k hk.2 hk.1
  intro h
  refine ⟨fun k hk ki => h k ⟨ki,hk⟩,?_⟩
  intro k hk
  by_cases ki : k = i
  · rw [ki]
    exact shift_portable M ⟨x,rowFixed_mem.mpr (fun j hj => h j (Finset.mem_erase.mp hj)),rfl⟩
  rw [h k ⟨ki,hk⟩]
  exact Submodule.zero_mem _


end CatLib.Frobenius.External.Chord.PacketTest
