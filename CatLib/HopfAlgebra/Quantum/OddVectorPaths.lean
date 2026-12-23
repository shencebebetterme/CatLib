/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-24 05:29:28 +08:00
-/
module

public import CatLib.HopfAlgebra.Quantum.OddVector

/-! # The mixed and Serre relations for the odd orthogonal weight string -/

@[expose] public section
namespace CatLib.QuantumGroup.OddVector
open Lusztig ShortGraph
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000
variable {n : ℕ} (hn : 2 ≤ n)
local notation "G" => graph hn

theorem path (s t : Half) (i j : Fin n) (a : Fin (2*n+1))
    (nz : (G).step t j ((G).arrow s i a) ≠ none) :
    ∃ b c, link s i a b ∧ link t j b c ∧
      (G).step t j ((G).arrow s i a) =
        some (c,(if a.val = n then 1 else 0) + (if b.val = n then 1 else 0)) := by
  obtain ⟨b,c,r,m,u,v,w⟩ := follow hn _ _ _ nz
  obtain ⟨ha,rfl⟩ := (arrow hn _ _ _ _ _).mp u
  obtain ⟨hb,rfl⟩ := (arrow hn _ _ _ _ _).mp v
  exact ⟨b,c,ha,hb,w⟩

theorem triple (s : Half) (i j k : Fin n) (a : Fin (2*n+1))
    (nz : (G).step s k ((G).step s j ((G).arrow s i a)) ≠ none) :
    ∃ b c d, link s i a b ∧ link s j b c ∧ link s k c d := by
  obtain ⟨c,d,r,m,u,v,_⟩ := follow hn _ _ _ nz
  obtain ⟨b,e,h,g,w⟩ := path hn s s i j a (by rw [u]; simp)
  rw [u,Option.some.injEq,Prod.mk.injEq] at w
  rw [← w.1] at g
  exact ⟨b,c,d,h,g,((arrow hn _ _ _ _ _).mp v).1⟩

theorem alternating (s : Half) (i j : Fin n) (a : Fin (2*n+1)) :
    (G).step s i ((G).step s j ((G).arrow s i a)) = none := by
  by_contra ne
  obtain ⟨b,c,d,u,v,w⟩ := triple hn _ _ _ _ _ ne
  cases s <;> simp only [link] at u v w <;> omega

theorem cross (i j : Fin n) (ne : i ≠ j) (a : Fin (2*n+1)) :
    (G).step .pos i ((G).arrow .neg j a) = (G).step .neg j ((G).arrow .pos i a) := by
  apply Eq.trans (b := none) _ (Eq.symm _)
  all_goals
    by_contra nz
    obtain ⟨b,c,u,v,_⟩ := path hn _ _ _ _ _ nz
    simp only [link] at u v
    omega

theorem twice (d : Fin n → ℕ) (s : Half) (i : Fin n) (a : Fin (2*n+1)) :
    (G).Scaled d i ((G).second s i a) ((G).square s i a) := by
  unfold second square
  by_cases h : (G).step s i ((G).arrow s i a) = none
  · exact Or.inl ⟨by rw [h]; rfl,h⟩
  obtain ⟨b,c,u,v,e⟩ := path hn _ _ _ _ _ h
  have hi : i = short hn := by
    cases s <;> simp only [short,Fin.ext_iff,link] at u v ⊢ <;> omega
  refine Or.inr ⟨congrArg d hi,?_⟩
  rw [e]
  simp only [Option.map_some,scale,Option.some.injEq,Prod.mk.injEq,true_and,eq_self]
  cases s <;> simp only [link] at u v <;> split_ifs <;> omega

theorem distant (s : Half) (i j : Fin n) (dist : i.val+1 ≠ j.val ∧ j.val+1 ≠ i.val)
    (ne : i ≠ j) (a : Fin (2*n+1)) : (G).step s i ((G).arrow s j a) = none := by
  by_contra nz
  obtain ⟨b,c,u,v,_⟩ := path hn _ _ _ _ _ nz
  cases s <;> simp only [link] at u v <;> omega

theorem step_scale (s : Half) (i : Fin n) (r : ℕ) (x : State (Fin (2*n+1))) :
    (G).step s i (scale r x) = scale r ((G).step s i x) := by
  obtain _|⟨a,m⟩ := x
  · rfl
  simp only [step,scale]
  cases (G).arrow s i a <;> simp [Nat.add_assoc]

theorem bond (d : Fin n → ℕ) (s : Half) (i j : Fin n) (ne : i ≠ j)
    (a : Fin (2*n+1)) :
    (G).Bond d (CartanMatrix.B n).transpose s i j a := by
  by_cases far : i.val+1 ≠ j.val ∧ j.val+1 ≠ i.val
  · refine Or.inl ⟨?_,(distant hn s i j far ne a).trans (distant hn s j i far.symm ne.symm a).symm⟩
    simp [CartanMatrix.B,ne.symm,far.1,far.2]
  by_cases hi : i.val + 1 = n
  · refine Or.inr (Or.inr ⟨?_,?_,?_⟩)
    · simp only [Matrix.transpose_apply,CartanMatrix.B,Matrix.of_apply,Fin.ext_iff]
      split_ifs <;> omega
    · rw [alternating]; rfl
    cases (G).arrow s i a with
    | none => rfl
    | some y =>
      obtain ⟨b,r⟩ := y
      rw [step,step_scale,step_scale,alternating]
      rfl
  refine Or.inr (Or.inl ⟨?_,Or.inl ⟨?_,Or.inl ⟨alternating hn s i j a,?_⟩⟩⟩)
  · simp only [Matrix.transpose_apply,CartanMatrix.B,Matrix.of_apply,Fin.ext_iff]
    split_ifs <;> omega
  all_goals
    by_contra nz
    obtain ⟨b,c,e,u,v,w⟩ := triple hn _ _ _ _ _ nz
    cases s <;> simp only [link] at u v w <;> omega

theorem comm (d : Fin n → ℕ) (i : Fin n) (a : Fin (2*n+1)) :
    (G).Commutator d i a := by
  have hz : i.val+1 = n → d i = d (short hn) := by
    intro h
    exact congrArg d (by simp only [short,Fin.ext_iff]; omega)
  simp only [Commutator,graph,step,scale]
  split_ifs <;> simp only <;> (try split_ifs) <;>
    simp only [Option.some.injEq,Prod.mk.injEq,Fin.ext_iff,reduceCtorEq,label] <;>
    split_ifs <;> first | omega | simp_all
  all_goals omega

theorem valid (d : Fin n → ℕ) : (G).Valid d (CartanMatrix.B n).transpose where
  coord := coord hn
  twice := twice hn d
  cube s i a := alternating hn s i i a
  comm := comm hn d
  cross := cross hn
  bond := bond hn d

end CatLib.QuantumGroup.OddVector
