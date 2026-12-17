/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-14 11:53:12 +08:00
-/
module

public import CatLib.FusionCategory.Frobenius.IntervalExchange

/-! # Generation of the pure braid group by consecutive twists -/

@[expose] public section
noncomputable section
namespace CatLib.Frobenius.Disk
open ArtinBraid Intervals Sphere
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 650000

variable {n p : ℕ}

/-- A normalizing calculation that also allows extra conjugation-invariant
relations, such as the twists trivial on the sphere. -/
def intervals (n p : ℕ) (S : Set (GroupOn n)) : Subgroup (GroupOn n) :=
  Subgroup.closure {g | g ∈ S ∨ ∃ i l, p ≤ i ∧ i+l ≤ n ∧ twist (strand n) i l = g}

variable {S : Set (GroupOn n)}

theorem intervals_mem (i l : ℕ) (lo : p ≤ i) (hi : i+l ≤ n) :
    twist (strand n) i l ∈ intervals n p S :=
  Subgroup.subset_closure (.inr ⟨i,l,lo,hi,rfl⟩)

theorem strand_normalizes (hS : ∀ g ∈ S, ∀ a, a*g*a⁻¹ ∈ S)
    (k : ℕ) (hk : k+1 < n) (hp : p ≤ k) :
    strand n k ∈ Subgroup.normalizer (intervals n p S) := by
  let P := intervals n p S
  let a := strand n k
  have conj : P ≤ P.comap (MulAut.conj a).toMonoidHom := by
    apply (Subgroup.closure_le _).mpr
    rintro g (h|⟨i,l,pi,hl,rfl⟩)
    · change a*g*a⁻¹ ∈ P
      exact Subgroup.subset_closure (Or.inl (hS g h a))
    · exact conjugate_mem (strand_artin n) P p (fun _ _ => intervals_mem _ _) k i l hk hp pi hl
  have sq : a ^ 2 ∈ P := by
    rw [show a^2 = twist (strand n) k 2 from (twist_two (s := strand n) k).symm]
    exact intervals_mem _ _ hp hk
  apply Subgroup.mem_normalizer_iff.mpr
  intro g
  refine ⟨fun hg => conj hg,fun hg => ?_⟩
  have e : a * (a * g * a⁻¹) * a⁻¹ ∈ P := conj hg
  simpa only [pow_two,mul_assoc,mul_inv_rev,inv_mul_cancel_left,inv_mul_cancel,
    mul_one] using P.mul_mem (P.mul_mem (P.inv_mem sq) e) sq

theorem pure_intervals (n : ℕ) :
    (endpointPerm n).ker = intervals n 0 ∅ := by
  apply le_antisymm
  · have normal : (intervals n 0 ∅).Normal := by
      apply Subgroup.normalizer_eq_top_iff.mp
      apply top_unique
      rw [← show Subgroup.closure (Set.range (generator n)) = ⊤ by
        rw [generator,PresentedGroup.closure_range_of],Subgroup.closure_le]
      rintro _ ⟨i,rfl⟩
      have H := strand_normalizes (n := n) (S := ∅) (p := 0) (by simp) i.val
        (by omega) (Nat.zero_le _)
      simpa only [strand,dite_eq_left (show i.val+1 < n by omega),Fin.eta,SetLike.mem_coe] using H
    rw [pure_eq]
    apply Subgroup.normalClosure_le_normal
    rintro _ ⟨i,rfl⟩
    have H := intervals_mem (n := n) (S := ∅) i.val 2 (Nat.zero_le _) (by omega)
    simpa only [twist_two,strand,dite_eq_left (show i.val+1 < n by omega),Fin.eta,SetLike.mem_coe] using H
  · apply (Subgroup.closure_le _).mpr
    rintro _ (h|⟨i,l,_,hi,rfl⟩)
    · exact h.elim
    · exact (interval_twist _ _ _ hi).pure

end CatLib.Frobenius.Disk
