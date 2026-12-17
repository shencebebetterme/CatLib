/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-16 03:47:02 +08:00
-/
module

public import CatLib.FusionCategory.Frobenius.ShiftedTraces
public import Mathlib.Data.List.Chain

/-! # Simple cycles suffice for rank-one trace tests

In a shortest word with nonintegral trace all the image lines are
independent. Consecutive letters, including the last and the first,
cannot commute. The labels therefore form a simple cycle in the
graph of noncommuting pairs.
-/

@[expose] public section
noncomputable section
namespace CatLib.Frobenius.RankOneUpdate
open Module
open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000

variable {V ι : Type} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
    (F : ι → End ℂ V)
local notation "tr" => LinearMap.trace ℂ V
local notation "W" => (fun l : List ι => List.prod (List.map F l))

omit [FiniteDimensional ℂ V] in
private theorem labels {l : List (End ℂ V)} (h : ∀ x ∈ l, x ∈ Set.range F) :
    ∃ p, List.map F p = l := by
  induction l with
  | nil => exact ⟨[],rfl⟩
  | cons x l ih =>
    obtain ⟨i,rfl⟩ := h _ List.mem_cons_self
    obtain ⟨p,rfl⟩ := ih fun y hy => h y (List.mem_cons_of_mem _ hy)
    exact ⟨i::p,rfl⟩

variable (rank : ∀ i, RankOneOrZero (F i))
include rank

private theorem distinct_labels {a : ι} {l : List ι} (prior : Tests (Set.range F) l.length)
    (bad : ¬ IsIntegral ℤ (tr (W (a::l)))) : (a::l).Nodup := by
  choose u φ eq using rank
  let s := (a::l).toFinset.image u
  let U := Submodule.span ℂ (s : Set V)
  have bound : l.length + 1 ≤ finrank ℂ U := by
    rw [← List.length_map (f := F) (as := l)]
    apply rank_one_span (F a) (l.map F) _ _ bad
    · intro B hb x
      rw [← List.map_cons] at hb
      obtain ⟨i,hi,rfl⟩ := List.mem_map.mp hb
      rw [eq,LinearMap.smulRight_apply]
      exact U.smul_mem _ (Submodule.subset_span
        (Finset.mem_image.mpr ⟨i,List.mem_toFinset.mpr hi,rfl⟩))
    · intro B hb
      rw [← List.map_cons] at hb
      obtain ⟨i,_,rfl⟩ := List.mem_map.mp hb
      exact ⟨u i,φ i,eq i⟩
    intro x sub len
    rw [List.length_map] at len
    apply prior x _ len
    intro y hy
    have h := sub y hy
    rw [← List.map_cons] at h
    obtain ⟨i,_,rfl⟩ := List.mem_map.mp h
    exact Set.mem_range_self _
  have h : (a::l).length ≤ (a::l).toFinset.card :=
    bound.trans ((finrank_span_finset_le_card s).trans Finset.card_image_le)
  exact (Multiset.toFinset_card_eq_card_iff_nodup (m := ((a::l) : Multiset ι))).mp
    (le_antisymm (List.toFinset_card_le _) h)

private theorem no_pair {l : List ι} (prior : Tests (Set.range F) (l.length-1))
    (bad : ¬ IsIntegral ℤ (tr (W l))) (p q : List ι) (x y : ι)
    (eq : l = p ++ x::y::q) : ¬ Commute (F x) (F y) := by
  intro c
  subst l
  apply bad
  simp only [List.map_append,List.map_cons,List.prod_cons,List.prod_append]
  rw [← mul_assoc (F x)]
  rcases rank_one_commuting (rank x) (rank y) c with e|e
  · rw [e,zero_mul,mul_zero,map_zero]; exact isIntegral_zero
  rw [e,smul_mul_assoc,mul_smul_comm,map_smul,smul_eq_mul]
  have eval (t : List ι) (len : t.length ≤ p.length + q.length + 1) :
      IsIntegral ℤ (tr (W t)) := by
    apply prior
    · intro X h
      obtain ⟨i,_,rfl⟩ := List.mem_map.mp h
      exact Set.mem_range_self _
    simp only [List.length_append,List.length_cons,List.length_map]
    omega
  apply IsIntegral.mul
  · simpa using eval [y] (by simp)
  simpa using eval (p ++ x::q) (by simp; omega)

theorem cycle_tests {n : ℕ} (two : Tests (Set.range F) 2)
    (test : ∀ (a : ι) (l : List ι), 3 ≤ l.length+1 → l.length+1 ≤ n →
      (a::l).Nodup → (a::l ++ [a]).IsChain (fun i j => ¬ Commute (F i) (F j)) →
      Tests (Set.range F) l.length → IsIntegral ℤ (tr (W (a::l)))) : Tests (Set.range F) n := by
  intro x hx len
  induction d : x.length using Nat.strong_induction_on generalizing x with
  | h d ih =>
    by_cases small : x.length ≤ 2
    · exact two x hx small
    obtain ⟨_|⟨a,l⟩,rfl⟩ := labels F hx
    · simp at small
    simp only [List.length_map,List.length_cons] at d len small
    have prior : Tests (Set.range F) l.length :=
      fun t ht u => ih _ (by omega) t ht (by omega) rfl
    by_contra bad
    apply bad
    apply test a l (by omega) len (distinct_labels F rank prior bad) _ prior
    apply List.isChain_iff_forall_rel_of_append_cons_cons.mpr
    intro i j p q e
    cases q using List.reverseRecOn with
    | nil =>
      rw [show p ++ [i,j] = (p ++ [i]) ++ [j] by simp] at e
      obtain ⟨u,v⟩ := List.append_inj e (by
        have t := congrArg List.length e
        simp only [List.length_append,List.length_cons,List.length_nil] at t ⊢
        omega)
      have h : j = a := (List.singleton_inj.mp v).symm
      subst j
      have r : (a::l) = p ++ [i] := u
      cases p with
      | nil => simp at r; rw [r.2] at small; simp at small
      | cons b p =>
        obtain ⟨rfl,rfl⟩ := List.cons.inj r
        apply no_pair F rank (l := i::a::p) (by simpa using prior) _ [] p i a rfl
        change ¬ IsIntegral ℤ (tr (F i * (F a * (List.map F p).prod)))
        change ¬ IsIntegral ℤ (tr (F a * (List.map F (p ++ [i])).prod)) at bad
        rw [LinearMap.trace_mul_comm,mul_assoc]
        simpa only [List.map_append,List.map_singleton,List.prod_append,List.prod_singleton] using bad
    | append_singleton q b =>
      rw [show p ++ (i::j::(q ++ [b])) = (p ++ (i::j::q)) ++ [b] by simp] at e
      have h := (List.append_inj e (by
        have t := congrArg List.length e
        simp only [List.length_append,List.length_cons,List.length_nil] at t ⊢
        omega)).1
      exact no_pair F rank (l := a::l) (by simpa using prior) bad p q i j h

end CatLib.Frobenius.RankOneUpdate
