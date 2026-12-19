/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-19 14:09:22 +08:00
-/
module

public import CatLib.FusionCategory.Frobenius.PacketAction

/-! # Preserving a nonzero trace while imposing commuting symmetries -/
@[expose] public section
noncomputable section
namespace CatLib.Frobenius.External.Chord.PacketTest
open Sphere Disk.Cuts Boundary AffineImage groupCohomology TwistQuotient Module
open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1100000

variable {n r : ℕ} {S : Finset ℕ}
    {l p q c : S} (B : Rep.{0} ℂ (orderedMoving (n := n) r 1 S))
local notation "D" => packetStep (S := S) n r p q
local notation "N" => packet (n := n) r p q
local notation "T" => bothEnds (S := S) n r
open Defect



section
variable {V : Type} [AddCommGroup V] [Module ℂ V] {ι : Type}
    (U : Submodule ℂ V) (τ : V →ₗ[ℂ] ℂ) (A : ι → End ℂ V)

/-- A finite family of commuting periodic maps preserves a common
trace-one point whenever the invariant functional is nonzero on U. -/
theorem invariant_trace (s : Finset ι) (hr : 0 < r)
    (per : ∀ i ∈ s, A i ^ r = 1) (keep : ∀ i ∈ s, ∀ z ∈ U, A i z ∈ U)
    (same : ∀ i ∈ s, ∀ z, τ (A i z) = τ z)
    (comm : ∀ i ∈ s, ∀ j ∈ s, Commute (A i) (A j))
    (hit : ∃ z ∈ U, τ z ≠ 0) :
    ∃ z ∈ U, τ z = 1 ∧ ∀ i ∈ s, A i z = z := by
  induction s using Finset.induction_on with
  | empty =>
    obtain ⟨z,hz,ne⟩ := hit
    exact ⟨(τ z)⁻¹ • z,U.smul_mem _ hz,by rw [map_smul,smul_eq_mul,inv_mul_cancel₀ ne],by simp⟩
  | @insert i s _ ih =>
    have hi := Finset.mem_insert_self i s
    have sub := Finset.subset_insert i s
    obtain ⟨z,hz,one,fix⟩ := ih (fun _ h => per _ (sub h)) (fun _ h => keep _ (sub h))
      (fun _ h => same _ (sub h)) (fun _ h _ g => comm _ (sub h) _ (sub g))
    have aux (k : ℕ) : (A i ^ k) z ∈ U ∧ τ ((A i ^ k) z) = 1 := by
      induction k with
      | zero => simpa only [pow_zero,End.one_apply] using And.intro hz one
      | succ k prev =>
        rw [pow_succ',End.mul_apply,same i hi]
        exact ⟨keep i hi _ prev.1,prev.2⟩
    refine ⟨(r : ℂ)⁻¹ • ∑ k ∈ Finset.range r, (A i ^ k) z,
      U.smul_mem _ (U.sum_mem fun k _ => (aux k).1),?_,?_⟩
    · rw [map_smul,map_sum]
      simp only [(show ∀ k : ℕ, τ ((A i ^ k) z) = 1 from fun k => (aux k).2),
        Finset.sum_const,Finset.card_range,nsmul_eq_mul,mul_one,smul_eq_mul]
      exact inv_mul_cancel₀ (Nat.cast_ne_zero.mpr hr.ne')
    intro j hj
    rw [map_smul,map_sum]
    apply congrArg ((r : ℂ)⁻¹ • ·)
    rcases Finset.mem_insert.mp hj with e|h
    · subst j
      have h := Finset.sum_range_sub (fun k => (A i ^ k) z) r
      rw [Finset.sum_sub_distrib,per _ hi,pow_zero,sub_self,sub_eq_zero] at h
      simpa only [← End.mul_apply,← pow_succ'] using h
    exact Finset.sum_congr rfl fun k _ => by
      rw [← End.mul_apply,((comm j hj i hi).pow_right k).eq,End.mul_apply,fix _ h]
end

end CatLib.Frobenius.External.Chord.PacketTest
