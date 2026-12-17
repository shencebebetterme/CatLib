/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-16 03:49:46 +08:00
-/
module

public import CatLib.FusionCategory.Frobenius.SimpleCycleTest

/-! # Rank-one letters whose noncommutation graph lies in a pentagon -/

@[expose] public section
noncomputable section
namespace CatLib.Frobenius.RankOneUpdate.PentagonWalk
open Module
open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 850000

abbrev Index := Fin 5

def step (t : Bool) (i : Index) := if t then i+1 else i-1

def tour (t : Bool) (a : Index) : List Index :=
  let s := step t
  [a,s a,s (s a),s (s (s a)),s (s (s (s a)))]

variable {V : Type} [AddCommGroup V] [Module ℂ V]
    (F : Index → End ℂ V) (far : ∀ i, Commute (F i) (F (i+2)))

local notation "N" => (fun i j => ¬ Commute (F i) (F j))

include far

theorem neighbor {x y : Index} (h : N x y) : ∃ t, y = step t x := by
  have cases : ∀ x y : Index, x = y ∨ y = x+2 ∨ x = y+2 ∨ ∃ t, y = step t x := by decide
  rcases cases x y with e|e|e|e
  · exact (h (e ▸ Commute.refl _)).elim
  · exact (h (e.symm ▸ far _)).elim
  · exact (h (e.symm ▸ (far _).symm)).elim
  exact e

theorem follow {x y z : Index} {t : Bool} (e : y = step t x) (h : N y z) (ne : x ≠ z) :
    z = step t y := by
  obtain ⟨u,a⟩ := neighbor F far h
  have f : ∀ t u : Bool, ∀ x, x ≠ step u (step t x) → step u (step t x) = step t (step t x) :=
    by decide
  subst z y
  exact f _ _ _ ne

theorem classify {a : Index} {l : List Index} (len : 3 ≤ l.length+1)
    (nodup : (a::l).Nodup) (chain : (a::l ++ [a]).IsChain N) :
    ∃ t, a::l = tour t a := by
  have le := (a::l).toFinset.card_le_univ
  rw [List.toFinset_card_of_nodup nodup,List.length_cons,Fintype.card_fin] at le
  obtain ⟨b,c,r,rfl⟩ : ∃ b c r, l = b::c::r := by
    rcases l with _|⟨b,_|⟨c,r⟩⟩ <;> simp_all
  simp only [List.cons_append,List.isChain_cons_cons] at chain
  obtain ⟨t,rfl⟩ := neighbor F far chain.1
  have ec := follow F far rfl chain.2.1 (show a ≠ c from by simp at nodup; tauto)
  subst c
  have stop : ∀ t : Bool, ∀ a, a ≠ step t (step t (step t a)) ∧
      a ≠ step t (step t (step t (step t a))) := by decide
  rcases r with _|⟨d,r⟩
  · exact ((stop t a).1 (follow F far rfl (List.isChain_cons_cons.mp chain.2.2).1
      (by simp at nodup; grind))).elim
  simp only [List.cons_append,List.isChain_cons_cons] at chain
  have ed := follow F far (t := t) (x := step t a) rfl chain.2.2.1 (by simp at nodup; tauto)
  subst d
  rcases r with _|⟨e,r⟩
  · exact ((stop t a).2 (follow F far rfl (List.isChain_cons_cons.mp chain.2.2.2).1
      (by simp at nodup; grind))).elim
  simp only [List.cons_append,List.isChain_cons_cons] at chain
  have ee := follow F far (t := t) (x := step t (step t a)) rfl chain.2.2.2.1 (by simp at nodup; tauto)
  subst e
  have : r = [] := by
    apply List.length_eq_zero_iff.mp
    simp only [List.length_cons] at le
    omega
  subst r
  exact ⟨t,rfl⟩

variable [FiniteDimensional ℂ V] (rank : ∀ i, RankOneOrZero (F i)) (two : Tests (Set.range F) 2)
include rank two

theorem four : Tests (Set.range F) 4 := by
  apply cycle_tests F rank two
  intro a l lo hi nodup chain _
  obtain ⟨t,h⟩ := classify F far lo nodup chain
  have e := congrArg List.length h
  simp [tour] at e
  omega

omit far rank two [FiniteDimensional ℂ V] in
theorem rotate (l : List Index) (a : Index) :
    LinearMap.trace ℂ V (List.map F (a::l)).prod =
      LinearMap.trace ℂ V (List.map F (l ++ [a])).prod := by
  rw [List.map_cons,List.prod_cons,List.map_append,List.prod_append,List.map_singleton,
    List.prod_singleton,LinearMap.trace_mul_comm]

theorem all (cycles : ∀ t, (tour t 0 ++ [0]).IsChain N →
      IsIntegral ℤ (LinearMap.trace ℂ V ((tour t 0).map F).prod)) (n : ℕ) :
    Tests (Set.range F) n := by
  apply cycle_tests F rank two
  intro a l lo _ nodup chain _
  obtain ⟨t,h⟩ := classify F far lo nodup chain
  rw [h] at chain ⊢
  have go (a) (c : (tour t a ++ [a]).IsChain N) :
      (tour t (step t a) ++ [step t a]).IsChain N ∧
      LinearMap.trace ℂ V ((tour t a).map F).prod =
        LinearMap.trace ℂ V ((tour t (step t a)).map F).prod := by
    have loop : ∀ t a, step t (step t (step t (step t (step t a)))) = a := by decide
    simp only [tour,loop,List.cons_append,List.nil_append,List.isChain_cons_cons] at c ⊢
    exact ⟨by tauto,rotate F _ _⟩
  apply (show ∀ i : Index, (tour t i ++ [i]).IsChain N →
    IsIntegral ℤ (LinearMap.trace ℂ V ((tour t i).map F).prod) from ?_) a chain
  intro i c
  have back (j) (h : (tour t j ++ [j]).IsChain N)
      (good : (tour t (step t j) ++ [step t j]).IsChain N →
        IsIntegral ℤ (LinearMap.trace ℂ V ((tour t (step t j)).map F).prod)) :
      IsIntegral ℤ (LinearMap.trace ℂ V ((tour t j).map F).prod) := by
    rw [(go j h).2]
    exact good (go j h).1
  cases t <;> fin_cases i <;> first
    | exact cycles _ c
    | exact back _ c (cycles _)
    | exact back _ c (fun h => back _ h (cycles _))
    | exact back _ c (fun h => back _ h (fun k => back _ k (cycles _)))
    | exact back _ c (fun h => back _ h (fun k => back _ k (fun z => back _ z (cycles _))))

end CatLib.Frobenius.RankOneUpdate.PentagonWalk
