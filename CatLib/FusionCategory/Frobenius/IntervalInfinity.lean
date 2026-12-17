/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-14 11:54:33 +08:00
-/
module

public import CatLib.FusionCategory.Frobenius.IntervalGeneration

/-! # Removing one marked point from the list of generating twists -/

@[expose] public section
noncomputable section
namespace CatLib.Frobenius.Disk
open ArtinBraid Intervals Sphere BraidPadding
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 650000

variable {n : ℕ}

theorem full_interval (n : ℕ) : twist (strand n) 0 n = fullTwist n := by
  have e : Places (strand n) 0 (MonoidHom.id (GroupOn n)) := by
    intro i
    rw [Nat.zero_add,strand,dite_eq_left (by omega)]
    rfl
  exact e.twist_map.symm

theorem complement_interval (n : ℕ) : OuterTwist (twist (strand (n+1)) 0 n) := by
  let a := rotation (n+1)
  let f := (MulAut.conj a⁻¹).toMonoidHom.comp (addStrand n)
  have e : Places (strand (n+1)) 0 f := by
    intro i
    change a⁻¹ * addStrand n (generator n i) * a⁻¹⁻¹ = _
    rw [addStrand_generator,inv_inv,Nat.zero_add,strand,dite_eq_left (by omega)]
    have eq : a * generator (n+1) ⟨i.val,by omega⟩ =
        generator (n+1) (shift n i) * a := by
      simpa only [pow_one,shift,a] using rotation_power (n := n+1) ⟨i.val,by omega⟩ 1 (by simp only; omega)
    rw [mul_assoc,← eq,inv_mul_cancel_left]
  rw [← e.twist_map]
  exact (OuterTwist.complement n).conjugate a⁻¹

/-- Include the relations killed by passage from disk to sphere. -/
def away (n : ℕ) := intervals n 1 {g | OuterTwist g}

theorem away_step (i : ℕ) (hi : 1 ≤ i) (hn : i+1 < n)
    (a : twist (strand n) 0 (i+1) ∈ away n)
    (b : twist (strand n) 0 (i+2) ∈ away n) :
    twist (strand n) 0 i ∈ away n := by
  have norm : strand n i ∈ Subgroup.normalizer (away n) :=
    strand_normalizes (S := {g | OuterTwist g}) (fun g h a => OuterTwist.conjugate h a) i hn hi
  have h := (Subgroup.mem_normalizer_iff.mp norm _).mp a
  have eq := right_exchange (strand_artin n) 0 i (by omega)
  rw [Nat.zero_add] at eq
  rw [eq,Intervals.residual,Nat.zero_add,twist_one,mul_one] at h
  have c : twist (strand n) i 2 ∈ away n := intervals_mem i _ hi hn
  have d := (away n).mul_mem ((away n).mul_mem h c) ((away n).mul_mem ((away n).inv_mem b) a)
  simpa only [show i+1+1 = i+2 from rfl,mul_assoc,inv_mul_cancel_left,inv_mul_cancel,mul_one,
    mul_inv_cancel_left] using d

theorem away_mem (n l : ℕ) (h : l ≤ n) : twist (strand n) 0 l ∈ away n := by
  suffices ∀ d k, k+d = n → twist (strand n) 0 k ∈ away n from this (n-l) l (by omega)
  intro d
  induction d using Nat.strong_induction_on with
  | h d ih =>
    intro k hk
    by_cases hk' : k = 0
    · simp [hk',twist]
    by_cases hd : d = 0
    · rw [show k = n by omega,full_interval]
      exact Subgroup.subset_closure (.inl (OuterTwist.full n))
    by_cases hd' : d = 1
    · subst d n
      exact Subgroup.subset_closure (.inl (complement_interval k))
    exact away_step _ (by omega) (by omega) (ih (d-1) (by omega) _ (by omega))
      (ih (d-2) (by omega) _ (by omega))

theorem pure_away (n : ℕ) : (endpointPerm n).ker = away n := by
  apply le_antisymm
  · rw [pure_intervals]
    apply (Subgroup.closure_le _).mpr
    rintro _ (h|⟨i,l,_,hi,rfl⟩)
    · exact h.elim
    · by_cases e : i = 0
      · subst i
        exact away_mem _ _ (by omega)
      exact intervals_mem _ _ (by omega) hi
  · apply (Subgroup.closure_le _).mpr
    rintro g (h|⟨i,l,_,hi,rfl⟩)
    · exact (OuterTwist.disk h).pure
    · exact (interval_twist _ _ _ hi).pure

end CatLib.Frobenius.Disk
