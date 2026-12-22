/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-22 17:16:56 +08:00
-/
module

public import CatLib.Models.WZW.Fields.TypeCGraph
public import CatLib.Models.WZW.Fields.TypeCNeighbors
public import CatLib.Models.WZW.Fields.DimensionSupport

/-! # The adjoint subcategory and individual dimension fields in type C -/

@[expose] public section
noncomputable section
namespace CatLib.WZW.TypeC
open CategoryTheory DynkinType IntermediateField Finset
open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000
variable {n k : ℕ} (hn : 2 ≤ n) (hk : 1 ≤ k)
local notation "T" => C n hn
local notation "V" => exterior hn hk 1
local notation "O" => Weight.vacuum (T) k
local notation "J" => Bool × Fin n
local notation "L" => Weight (T) k
local notation "Y" => exterior hn hk 2
local notation "Z" => Equiv.symm (dynkinCoordinates (T))
local notation "i₀" => (⟨0,by omega⟩ : Fin n)
local notation "i₁" => (⟨1,by omega⟩ : Fin n)
local notation "F" => Fin (n+1)

theorem move (a : L) (i j : F) (p : Adjacent i j) (h : affineLabel a i ≠ 0) :
    ∃ b, affineLabel b = affineLabel a + delta i j ∧ mult (V) a b ≠ 0 := by
  have u : ∀ x, 0 ≤ (affineLabel a + delta i j) x := by
    intro x
    have := affine_nonneg a x
    simp only [Pi.add_apply,delta]
    split_ifs <;> subst_vars <;> omega
  obtain ⟨b,e⟩ := affine_exists (t := T) (k := k) (fun _ => rfl) _ u
    (by simp [sum_add_distrib,affine_sum,sum_delta])
  exact ⟨b,e,by rw [vector_mult,ite_eq_left (show Edge hn a b from ⟨i,j,p,e⟩)]; exact one_ne_zero⟩

include hk in
theorem adjoint {a : L} (h : a.qdim ≠ 1) (S : L → Prop) (s : FusionClosed S) (m : S a) :
    ∀ b, Diagonal S b := by
  apply (generating hn hk).diagonal s
  by_cases inner : ∃ i : Fin n, i.val+1 < n ∧ a.val i ≠ 0
  · obtain ⟨i,p,u⟩ := inner
    exact vector_diagonal hn hk s (s.diagonal m _ (short_diagonal hn hk a i p u))
  push Not at inner
  have only (x : F) (p : 0 < x.val) (q : x.val < n) : affineLabel a x = 0 := by
    cases x using Fin.cases with
    | zero => simp at p
    | succ i =>
      rw [affine_succ]
      exact (show (a.val i : ℤ) = 0 by rw [inner i q,Nat.cast_zero])
  have right : affineLabel a (Fin.last n) ≠ 0 := by
    intro zero
    have eq : a = O := by
      apply Weight.degree_injective
      ext i
      rw [← affine_succ]
      change affineLabel a i.succ = 0
      by_cases e : i.succ = Fin.last n
      · exact e ▸ zero
      have hi : i.val < n := i.isLt
      have ne : i.val+1 ≠ n := fun g => e (Fin.ext g)
      exact only i.succ (by simp) (show i.val+1 < n by omega)
    exact h (by rw [eq,Weight.qdim_vacuum])
  have left : affineLabel a 0 ≠ 0 := by
    intro zero
    have eq : flipChain hn a = O := by
      apply Weight.degree_injective
      ext i
      rw [← affine_succ,flip_apply]
      change affineLabel a i.succ.rev = 0
      by_cases e : i.succ.rev = 0
      · exact e ▸ zero
      apply only
      · exact Fin.pos_of_ne_zero e
      simp only [Fin.val_rev,Fin.val_succ]
      omega
    apply h
    rw [← (generating hn hk).symmetry _ (flip_mult hn hk) a,eq,Weight.qdim_vacuum]
  obtain ⟨x,hx,u⟩ := move hn hk a 0 (⟨1,by omega⟩ : F) (Or.inl rfl) left
  obtain ⟨y,hy,v⟩ := move hn hk a (Fin.last n) (⟨n-1,by omega⟩ : F)
    (Or.inr (by simp; omega)) right
  have ne : x ≠ y := by
    intro e
    have z := congrFun (add_left_cancel (hx.symm.trans ((congrArg affineLabel e).trans hy))) 0
    simp only [delta,Fin.ext_iff,Fin.val_zero,Fin.val_last] at z
    split_ifs at z <;> omega
  obtain ⟨z,hz,p,q⟩ := common_diagonal ne u v
  exact vector_of_neighbor hn hk s z (s.diagonal m z q) p hz

local notation "B" => fusionBasedRingData (C := W (T) k) ℂ

include hk in
theorem label_trichotomy [Fintype (SimpleClass (W (C n hn) k))] (a : L) :
    a.labelField = ⊥ ∨ a.labelField = (B).globalFPField ∨ a.labelField = (B).simpleFPField :=
  a.label_trichotomy hk (adjoint hn hk)

end CatLib.WZW.TypeC
