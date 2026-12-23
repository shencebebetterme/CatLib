/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-24 05:31:33 +08:00
-/
module

public import CatLib.HopfAlgebra.Quantum.OddVectorPaths
public import CatLib.HopfAlgebra.Quantum.OppositeWeights
public import Mathlib.RingTheory.RootsOfUnity.PrimitiveRoots

/-! # Cyclicity of the extremal vectors in the odd orthogonal module -/

@[expose] public section
noncomputable section
namespace CatLib.QuantumGroup.OddVector
open Lusztig ShortGraph
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000
variable {n : ℕ} (hn : 2 ≤ n)
local notation "L" => Fin (2*n+1)
local notation "G" => graph hn

open Module
variable {k : Type} [Field k] (D : Datum k (Fin n)) (h : (graph hn).Valid D.d D.A)
local notation "V" => Fin (2*n+1) → k
local notation "ρ" => ShortGraph.action (graph hn) D h
local notation "B" => Pi.basisFun k (Fin (2*n+1))

theorem two_ne {l : ℕ} (hl : 4 < l) (hq : IsPrimitiveRoot (D.param (short hn)) l) :
    (G).two D ≠ 0 := by
  let q := D.param (short hn)
  change quantumInteger k q 2 ≠ 0
  apply div_ne_zero _ (sub_ne_zero.mpr (D.admissible (short hn)))
  apply sub_ne_zero.mpr
  intro e
  have z : q ^ (2:ℤ) = q ^ (-2:ℤ) := Units.ext (by simpa only [Units.val_zpow_eq_zpow_val] using e)
  have eq : q ^ (4:ℕ) = 1 := by
    rw [← zpow_natCast,show (↑(4:ℕ) : ℤ) = 2+2 from rfl,zpow_add]
    nth_rw 1 [z]
    rw [zpow_neg,inv_mul_cancel]
  exact (not_le.mpr hl) (Nat.le_of_dvd (by decide) (hq.dvd_of_pow_eq_one 4 eq))

theorem adjacent (a : Fin (2*n)) :
    ∃ i : Fin n, link .neg i a.castSucc a.succ ∧ link .pos i a.succ a.castSucc := by
  by_cases e : a.val < n
  · exact ⟨⟨a.val,e⟩,by simp [link]⟩
  refine ⟨⟨2*n-1-a.val,by omega⟩,?_⟩
  simp [link]
  omega

theorem reach (nz : (G).two D ≠ 0) {s : Half} {i : Fin n} {a b : Fin (2*n+1)}
    (ab : link s i a b) : ∃ r, ρ r (B a) = B b := by
  let m := if a.val = n then 1 else 0
  have e := (arrow hn s i a b m).mpr ⟨ab,rfl⟩
  have t : ((G).two D)^m ≠ 0 := pow_ne_zero _ nz
  cases s
  · refine ⟨(((G).two D)^m)⁻¹ • E D i,?_⟩
    rw [map_smul,LinearMap.smul_apply,E,action_gen,ShortGraph.generator,op_basis,e,vector,inv_smul_smul₀ t]
  refine ⟨(((G).two D)^m)⁻¹ • F D i,?_⟩
  rw [map_smul,LinearMap.smul_apply,F,action_gen,ShortGraph.generator,op_basis,e,vector,inv_smul_smul₀ t]

theorem spans (a : Fin (2*n+1)) (all : ∀ b, ∃ r, ρ r (B a) = B b) (x : Fin (2*n+1) → k) :
    ∃ r, ρ r (B a) = x := by
  choose r hr using all
  exact ⟨∑ b, (B).repr x b • r b, by
    simp only [map_sum,map_smul,LinearMap.sum_apply,LinearMap.smul_apply,hr]
    exact (B).sum_repr x⟩

theorem extremal (nz : (G).two D ≠ 0) (a : Fin (2*n+1)) (ha : a = 0 ∨ a = Fin.last (2*n))
    (x : Fin (2*n+1) → k) : ∃ r, ρ r (B a) = x := by
  apply spans
  have step {b c : Fin (2*n+1)} {s i} (e : link s i b c) (u : ∃ r, ρ r (B a) = B b) :
      ∃ r, ρ r (B a) = B c := by
    obtain ⟨r,hr⟩ := u
    obtain ⟨t,ht⟩ := reach hn D h nz e
    exact ⟨t*r,by rw [map_mul,End.mul_apply,hr,ht]⟩
  rcases ha with rfl|rfl
  · refine Fin.induction ⟨1,by simp⟩ ?_
    intro b e
    obtain ⟨i,g,_⟩ := adjacent b
    exact step g e
  refine Fin.reverseInduction ⟨1,by simp⟩ ?_
  intro b e
  obtain ⟨i,_,g⟩ := adjacent b
  exact step g e

theorem down_at {i : Fin n} {a b : Fin (2*n+1)} (ab : link .neg i a b)
    (x : Fin (2*n+1) → k) :
    ρ (F D i) x b = x a * (G).two D ^ (if a.val = n then 1 else 0) := by
  conv_lhs => rw [F,action_gen,ShortGraph.generator,← (B).sum_repr x]
  simp only [map_sum,map_smul,Pi.smul_apply,Finset.sum_apply,op_basis]
  rw [Finset.sum_eq_single a]
  · rw [(arrow hn _ _ a b _).mpr ⟨ab,rfl⟩]
    simp [vector,Pi.basisFun_apply,Pi.basisFun_repr]
  · intro c _ ne
    cases e : (G).arrow .neg i c with
    | none => simp [vector]
    | some y =>
      obtain ⟨d,m⟩ := y
      have cd := ((arrow hn _ _ _ _ _).mp e).1
      have u : b ≠ d := by simp only [link] at ab cd; omega
      simp [vector,Pi.basisFun_apply,Pi.single_eq_of_ne u]
  simp

theorem separates (nz : (G).two D ≠ 0) (x : Fin (2*n+1) → k)
    (zero : ∀ r, ρ r x (Fin.last (2*n)) = 0) : x = 0 := by
  have at_all (a : Fin (2*n+1)) : ∀ r, ρ r x a = 0 := by
    induction a using Fin.reverseInduction with
    | last => exact zero
    | cast i ih =>
      intro r
      obtain ⟨j,e,_⟩ := adjacent i
      have t := ih (F D j * r)
      rw [map_mul,End.mul_apply,down_at hn D h e] at t
      exact (mul_eq_zero.mp t).resolve_right (pow_ne_zero _ nz)
  funext a
  simpa using at_all a 1

end CatLib.QuantumGroup.OddVector
