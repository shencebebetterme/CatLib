/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-19 12:02:53 +08:00
-/
module

public import CatLib.FusionCategory.Frobenius.PacketProjected

/-! # Counting the cost of deleting one equation at a time -/
@[expose] public section
noncomputable section
namespace CatLib.Frobenius.External.Chord.PacketTest
open Sphere Disk.Cuts Boundary AffineImage groupCohomology TwistQuotient Module
open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 900000


variable {S : Finset ℕ} {p q : S}
    {W : Type} [AddCommGroup W] [Module ℂ W] (M : S → End ℂ W)

/-- A pair consists of a vector and the value shared by all retained rows. -/
def rows (p q : S) (J : Finset S) : Submodule ℂ (W × W) where
  carrier := {z | z.2 ∈ deletedValues p q M ∧
    ∀ i ∈ active p q, i ∉ J → M i z.1 - z.1 = z.2}
  zero_mem' := ⟨Submodule.zero_mem _,fun i _ _ => by simp⟩
  add_mem' := by
    rintro v w ⟨a,h⟩ ⟨b,k⟩
    refine ⟨Submodule.add_mem _ a b,fun i hi t => ?_⟩
    simp only [Prod.fst_add,Prod.snd_add,map_add,add_sub_add_comm,h i hi t,k i hi t]
  smul_mem' := by
    rintro a z ⟨h,k⟩
    refine ⟨Submodule.smul_mem _ a h,fun i hi t => ?_⟩
    simp only [Prod.smul_fst,Prod.smul_snd,map_smul,← smul_sub,k i hi t]

local notation "R" => rows M p q
local notation "P" => LinearMap.snd ℂ W W

theorem image_empty :
    (R ∅).map P = testValues M (active p q) := by
  ext u
  constructor
  · rintro ⟨z,h,rfl⟩
    exact ⟨z.1,fun i hi => h.2 i hi (by simp)⟩
  intro h
  obtain ⟨v,hv⟩ := h
  exact ⟨(v,u),⟨global_le_local ⟨v,hv⟩,fun i hi _ => hv i hi⟩,rfl⟩

theorem image_single (j : S) (hj : j ∈ active p q) :
    (R {j}).map P = deletedValues p q M := by
  ext u
  constructor
  · rintro ⟨z,h,rfl⟩; exact h.1
  intro h
  have hm := (Submodule.mem_iInf _).mp ((Submodule.mem_iInf _).mp h j) hj
  obtain ⟨v,hv⟩ := hm
  exact ⟨(v,u),⟨h,fun i hi e => hv i (Finset.mem_erase.mpr ⟨by simpa using e,hi⟩)⟩,rfl⟩

variable [FiniteDimensional ℂ W]

theorem row_count (A : Submodule ℂ (W × W)) :
    finrank ℂ A = finrank ℂ (A.map P) + finrank ℂ ↥(A ⊓ LinearMap.ker P) := by
  let F := (P).comp A.subtype
  have eq : (LinearMap.ker F).map A.subtype = A ⊓ LinearMap.ker P := by
    ext z
    constructor
    · rintro ⟨v,h,rfl⟩; exact ⟨v.property,h⟩
    intro h
    exact ⟨⟨z,h.1⟩,h.2,rfl⟩
  have e : LinearMap.range F = A.map P := by
    ext z
    constructor
    · rintro ⟨v,rfl⟩; exact ⟨_,v.property,rfl⟩
    rintro ⟨v,hv,rfl⟩
    exact ⟨⟨v,hv⟩,rfl⟩
  rw [← eq,Submodule.finrank_map_subtype_eq,← e,F.finrank_range_add_finrank_ker]

theorem count_deletions (J : Finset S) (sub : J ⊆ active p q) (k : ℕ)
    (gap : k + finrank ℂ (testValues M (active p q)) ≤ finrank ℂ (deletedValues p q M)) :
    finrank ℂ (R ∅) + J.card * k ≤ finrank ℂ (R J) := by
  induction J using Finset.induction_on with
  | empty => simp
  | @insert j J hj ih =>
    have h := sub (Finset.mem_insert_self _ _)
    have prev := ih (fun i hi => sub (Finset.mem_insert_of_mem hi))
    have small : R ∅ ≤ R {j} := fun _ a => ⟨a.1,fun i hi _ => a.2 i hi (by simp)⟩
    have diff : finrank ℂ (R ∅) + k ≤ finrank ℂ (R {j}) := by
      rw [row_count,row_count (R {j}),image_empty,image_single M _ h]
      have := Submodule.finrank_mono (inf_le_inf_right (LinearMap.ker P) small)
      omega
    have both : R J ⊓ R {j} ≤ R ∅ := by
      intro z hz
      refine ⟨hz.1.1,fun i hi _ => ?_⟩
      by_cases e : i = j
      · subst i; exact hz.1.2 j hi hj
      exact hz.2.2 i hi (by simpa using e)
    have le : R J ⊔ R {j} ≤ R (insert j J) := by
      apply sup_le
      · exact fun _ a => ⟨a.1,fun i hi e => a.2 i hi (fun h => e (Finset.mem_insert_of_mem h))⟩
      exact fun _ a => ⟨a.1,fun i hi e => a.2 i hi (by simpa using (not_or.mp
        (mt Finset.mem_insert.mpr e)).1)⟩
    have lo := Submodule.finrank_mono both
    have up := Submodule.finrank_mono le
    have := Submodule.finrank_sup_add_finrank_inf_eq (R J) (R {j})
    rw [Finset.card_insert_of_notMem hj,Nat.succ_mul]
    omega

end CatLib.Frobenius.External.Chord.PacketTest
