/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-19 11:41:21 +08:00
-/
module

public import CatLib.FusionCategory.Frobenius.PacketExchange
public import CatLib.FusionCategory.Frobenius.PacketBounds

/-! # The common image of all active motion differences -/
@[expose] public section
noncomputable section
namespace CatLib.Frobenius.External.Chord.PacketTest
open Sphere Disk.Cuts Boundary AffineImage groupCohomology TwistQuotient Module
open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 900000

variable {n r : ℕ} {S : Finset ℕ}
    {p q : S} (B : Rep.{0} ℂ (orderedMoving (n := n) r 1 S))
local notation "D" => packetStep (S := S) n r p q
local notation "N" => packet (n := n) r p q
variable {W : Type} [AddCommGroup W] [Module ℂ W]


def intersection (p q : S) (M : S → End ℂ W) : Submodule ℂ W :=
  ⨅ i : S, ⨅ (_ : i ≠ p), ⨅ (_ : i ≠ q), LinearMap.range (M i - 1)

variable {B} {b : cocycles₁ B} {x : S → B}
    [FiniteDimensional ℂ B] (w : WindowWitness B b x) (pq : Gap p q)
    {c : S} (qc : Gap q c) (first : ∀ i : S, p ≤ i)

include w pq

theorem inactive (i : S) (h : i = p ∨ i = q) (v : B) : transform b (D i) v = v := by
  have e : homogeneous b (bothEnds n r p q) = 1 := sub_eq_zero.mp (w.edge_zero pq)
  have a : homogeneous b (D i) = 1 := by
    rcases h with h|h
    · rw [h,packetStep,both_self,one_mul]
      have h := map_mul (homogeneous b) (bothEnds n r p q) (bothEnds n r p q)⁻¹
      rw [mul_inv_cancel,map_one,e,one_mul] at h
      exact h.symm
    rw [h,packetStep,both_self,inv_one,mul_one,both_swap,e]
  have z := (zero_iff b (D i) v).mp (by rw [a,sub_self,LinearMap.zero_apply])
  change B.ρ (D i) v - b (D i) = v
  rw [← z,sub_sub_cancel]

variable (M : S → End ℂ W)

omit pq [FiniteDimensional ℂ B] in
theorem displacement (i : S) (v : B) (f : intertwining B p q M) :
    f.val (transform b (D i) v - v) ∈ LinearMap.range (M i - 1) := by
  obtain ⟨k,_,hk⟩ := Finset.exists_mem_notMem_of_card_lt_card
    (show ({p,q,i} : Finset S).card < Finset.univ.card by
      rw [Finset.card_univ,Fintype.card_coe]
      exact lt_of_le_of_lt Finset.card_le_three (lt_of_lt_of_le (by decide) w.size))
  simp only [Finset.mem_insert,Finset.mem_singleton,not_or] at hk
  refine ⟨f.val (v - x k),?_⟩
  have h := solve_step w hk.1 hk.2.1 (Ne.symm hk.2.2)
  change M i (f.val (v - x k)) - f.val (v - x k) = f.val (B.ρ (D i) v - b (D i) - v)
  rw [← f.property i,← map_sub f.val,← h,map_sub (B.ρ (D i))]
  apply congrArg f.val
  abel

include qc first in
theorem common_bound [FiniteDimensional ℂ W] :
    finrank ℂ (intertwining B p q M) ≤ finrank ℂ (intersection p q M) := by
  obtain ⟨y,z,h⟩ := common_motion w pq qc first
  let F : intertwining B p q M →ₗ[ℂ] W := {
    toFun f := f.val (z-y)
    map_add' _ _ := rfl
    map_smul' _ _ := rfl }
  have mem (f) : F f ∈ intersection p q M := by
    simp only [intersection,Submodule.mem_iInf]
    intro i ip iq
    change f.val (z-y) ∈ _
    rw [← h i ip iq]
    exact displacement w M i y f
  refine LinearMap.finrank_le_finrank_of_injective (show Function.Injective (F.codRestrict _ mem) from ?_)
  apply (injective_iff_map_eq_zero _).mpr
  intro f hf
  apply cyclic_of_steps w (.inl pq) y f
  intro i
  by_cases off : i = p ∨ i = q
  · rw [inactive w pq i off,sub_self,map_zero]
  rw [h i (not_or.mp off).1 (not_or.mp off).2]
  exact congrArg Subtype.val hf

/-- Every packet projection lands in the sum of the active images. -/
theorem range_le (A : Submodule ℂ W)
    (le : ∀ i : S, i ≠ p → i ≠ q → LinearMap.range (M i - 1) ≤ A)
    (f : intertwining B p q M) : LinearMap.range f.val ≤ A := by
  let g := A.mkQ.comp f.val
  have equiv : g ∈ intertwining B p q (fun _ => 1) := by
    intro i v
    change A.mkQ (f.val (B.ρ (D i) v)) = A.mkQ (f.val v)
    by_cases off : i = p ∨ i = q
    · have h := difference b (D i) v 0
      rw [inactive w pq i off,inactive w pq i off,sub_zero] at h
      rw [← h]
    rw [f.property i,← sub_eq_zero,← map_sub,Submodule.mkQ_apply,Submodule.Quotient.mk_eq_zero]
    exact le i (not_or.mp off).1 (not_or.mp off).2 ⟨f.val v,rfl⟩
  have vanish : (⟨g,equiv⟩ : intertwining B p q (fun _ => 1)) = 0 := by
    apply cyclic_of_steps w (.inl pq) 0
    intro i
    change A.mkQ (f.val _) = 0
    rw [Submodule.mkQ_apply,Submodule.Quotient.mk_eq_zero]
    by_cases off : i = p ∨ i = q
    · rw [inactive w pq i off,sub_self,map_zero]; exact A.zero_mem
    exact le i (not_or.mp off).1 (not_or.mp off).2 (displacement w M i 0 f)
  rintro _ ⟨v,rfl⟩
  apply (Submodule.Quotient.mk_eq_zero _).mp
  exact DFunLike.congr_fun (congrArg Subtype.val vanish) v

end CatLib.Frobenius.External.Chord.PacketTest
