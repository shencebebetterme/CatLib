/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-16 03:57:48 +08:00
-/
module

public import CatLib.FusionCategory.Frobenius.PentagonExpansion

/-! # Testing the original twists along simple cycles -/

@[expose] public section
noncomputable section
namespace CatLib.Frobenius.RankOneUpdate
open Module
open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000

variable {V ι : Type} [AddCommGroup V] [Module ℂ V]
    (X F : ι → End ℂ V) (c : ι → ℂ) (ic : ∀ i, IsIntegral ℤ (c i))
    (eq : ∀ i, X i = F i + c i • 1)
local notation "M" => End ℂ V
local notation "tr" => LinearMap.trace ℂ V

include ic eq in
theorem shifted_difference {k : ℕ} (prior : Tests (Set.range F) k)
    (l : List ι) (len : l.length ≤ k+1) :
    IsIntegral ℤ (tr (l.map X).prod - tr (l.map F).prod) := by
  suffices ∀ p : List M, (∀ A ∈ p, A ∈ Set.range F) → p.length + l.length ≤ k+1 →
      IsIntegral ℤ (tr (p.prod * (l.map X).prod) - tr (p.prod * (l.map F).prod)) by
    simpa using this [] (by simp) (by simpa using len)
  clear len
  induction l with
  | nil => intro p _ _; rw [List.map_nil,List.map_nil,sub_self]; exact isIntegral_zero
  | cons i l ih =>
    intro p hp le
    rw [List.length_cons] at le
    have a := ih (p ++ [F i]) (by
      simp only [List.mem_append,List.mem_singleton]
      rintro A (h|rfl)
      · exact hp A h
      exact Set.mem_range_self _) (by simp; omega)
    rw [List.prod_append,List.prod_singleton,mul_assoc,mul_assoc] at a
    have t : IsIntegral ℤ (tr (p.prod * (l.map X).prod)) := by
      rw [← List.prod_append]
      apply prior.extend
      · intro A ha
        rcases List.mem_append.mp ha with h|h
        · exact Combination.mem (hp A h)
        obtain ⟨j,_,rfl⟩ := List.mem_map.mp h
        rw [eq]
        exact Combination.add (.mem (Set.mem_range_self _)) (.smul (ic j) .one)
      rw [List.length_append,List.length_map]
      omega
    rw [List.map_cons,List.map_cons,List.prod_cons,List.prod_cons,eq i,add_mul,
      smul_mul_assoc,one_mul,mul_add,mul_smul_comm,map_add,map_smul,smul_eq_mul,
      add_sub_right_comm]
    exact a.add ((ic i).mul t)

variable [FiniteDimensional ℂ V]

theorem shifted_cycles (rank : ∀ i, ScalarPlusRankOne (X i)) (two : Tests (Set.range X) 2)
    (test : ∀ a l, 3 ≤ List.length l + 1 → l.length + 1 ≤ finrank ℂ V →
      (a::l).Nodup → (a::l ++ [a]).IsChain (fun i j => ¬ Commute (X i) (X j)) →
      IsIntegral ℤ (tr ((a::l).map X).prod)) (n : ℕ) : Tests (Set.range X) n := by
  have data (i : ι) : ∃ (Y : M) (z : ℂ), RankOneOrZero Y ∧ IsIntegral ℤ z ∧ X i = Y + z • 1 := by
    obtain ⟨a,m,u,f,h,e,t⟩ := rank i
    exact ⟨_,a,⟨u,f,rfl⟩,IsIntegral.of_pow h (by rw [e]; exact isIntegral_one),t.trans (add_comm _ _)⟩
  choose Y z ry iz h using data
  have f : Shift (Set.range X) (Set.range Y) := by
    rintro _ ⟨i,rfl⟩
    exact ⟨_,⟨i,rfl⟩,_,iz i,h i⟩
  have g : Shift (Set.range Y) (Set.range X) := by
    rintro _ ⟨i,rfl⟩
    exact ⟨_,⟨i,rfl⟩,-z i,(iz i).neg,by rw [h,neg_smul,add_neg_cancel_right]⟩
  apply trace_cutoff (by rintro _ ⟨i,rfl⟩; exact rank i) _ n
  apply f.tests
  apply cycle_tests Y ry (g.tests two)
  intro a l lo hi nodup chain prior
  have t := test a l lo hi nodup (chain.imp fun i j ne c => ne (commute_deviations
    (show Commute (Y i + z i • 1) (Y j + z j • 1) by rw [← h,← h]; exact c)))
  have u := shifted_difference X Y z iz h prior (a::l) le_rfl
  simpa only [sub_sub_cancel] using t.sub u

end CatLib.Frobenius.RankOneUpdate
