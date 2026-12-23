/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-24 05:32:51 +08:00
-/
module

public import CatLib.HopfAlgebra.Quantum.OddVectorCyclic
public import CatLib.HopfAlgebra.Quantum.OppositeWeights
public import Mathlib.RingTheory.RootsOfUnity.PrimitiveRoots

/-! # Invariant form in the odd orthogonal module -/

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
local notation "ρ" => ShortGraph.action (graph hn) D h
local notation "B" => Pi.basisFun k (Fin (2*n+1))
local notation "lo" => Fin.last (2*n)
local notation "hi" => (0 : Fin (2*n+1))

theorem away (s : Half) (i : Fin n) (a : Fin (2*n+1))
    (none : ∀ b, ¬ link s i b a) (x : Fin (2*n+1) → k) :
    (G).op D s i x a = 0 := by
  rw [← (B).sum_repr x]
  simp only [map_sum,map_smul,Pi.smul_apply,Finset.sum_apply,op_basis]
  refine Finset.sum_eq_zero fun b _ => ?_
  cases e : (G).arrow s i b with
  | none => simp [vector]
  | some z =>
    obtain ⟨c,m⟩ := z
    have ne : a ≠ c := by
      rintro rfl
      exact none b (((arrow hn _ _ _ _ _).mp e).1)
    simp [vector,Pi.basisFun_apply,Pi.single_eq_of_ne ne]

theorem raise (i : Fin n) (x : Fin (2*n+1) → k) : ρ (E D i) x lo = 0 := by
  rw [E,action_gen,ShortGraph.generator]
  apply away
  intro b
  simp only [link,Fin.val_last]
  omega

theorem lower (i : Fin n) : ρ (F D i) (B lo) = 0 := by
  rw [F,action_gen,ShortGraph.generator,op_basis]
  have e : (G).arrow .neg i lo = none := by
    simp only [graph,Fin.val_last]
    split <;> first | rfl | omega
  rw [e,vector]

def character (i : Fin n) : kˣ := D.param i ^ label lo i

theorem wt (i : Fin n) : ρ (K D i) (B lo) = (character D i : k) • B lo := by
  rw [K,action_gen,ShortGraph.generator,diagonal_basis]
  rfl

theorem opposite (i : Fin n) : label lo i = -label hi i := by
  simp [label]
  split_ifs <;> omega

theorem dual (i : Fin n) (x : Fin (2*n+1) → k) :
    ρ (Kinv D i) x hi = x hi * character D i := by
  conv_lhs => rw [Kinv,action_gen,ShortGraph.generator,← (B).sum_repr x]
  simp only [map_sum,map_smul,Pi.smul_apply,Finset.sum_apply,diagonal_basis]
  rw [Finset.sum_eq_single hi]
  · rw [weight_inv,character,opposite]
    simp [Pi.basisFun_apply,weight,graph]
  · intro b _ ne
    simp [Pi.basisFun_apply,Pi.single_eq_of_ne (Ne.symm ne)]
  simp

theorem form (nz : (G).two D ≠ 0) :
    ∃ b : (Fin (2*n+1) → k) →ₗ[k] (Fin (2*n+1) → k) →ₗ[k] k,
      (∀ x, x ≠ 0 → ∃ y, b x y ≠ 0) ∧
      ∀ r x y, b (ρ r x) y = b x (ρ (HopfAlgebra.antipode k r) y) := by
  refine invariant_of_extremal ρ (B lo) (B hi) (LinearMap.proj lo) (LinearMap.proj hi)
    (character D) (by simp) (raise hn D h) (lower hn D h) (wt hn D h) ?_ ?_ ?_
    (dual hn D h) (extremal hn D h nz _ (Or.inr rfl))
    (extremal hn D h nz _ (Or.inl rfl)) (separates hn D h nz)
  · intro i
    rw [E,action_gen,ShortGraph.generator,op_basis]
    have e : (G).arrow .pos i hi = none := by
      simp only [graph,Fin.val_zero]
      split <;> first | rfl | omega
    rw [e,vector]
  · intro i x
    rw [LinearMap.proj_apply,F,action_gen,ShortGraph.generator]
    apply away
    intro b
    simp only [link,Fin.val_zero]
    omega
  intro i
  rw [Kinv,action_gen,ShortGraph.generator,diagonal_basis,weight_inv,character,opposite]
  rfl

theorem moves (nz : (G).two D ≠ 0) : ∃ i, ρ (E D i) ≠ 0 := by
  let a : Fin (2*n) := ⟨0,by omega⟩
  obtain ⟨i,_,e⟩ := adjacent a
  refine ⟨i,fun z => ?_⟩
  have t := congrArg (fun f : End k (Fin (2*n+1) → k) => f (B a.succ)) z
  change ρ (E D i) (B a.succ) = 0 at t
  rw [E,action_gen,ShortGraph.generator,op_basis,
    (arrow hn _ _ _ _ _).mpr ⟨e,rfl⟩,vector] at t
  exact smul_ne_zero (pow_ne_zero _ nz) ((B).ne_zero _) t

end CatLib.QuantumGroup.OddVector
