/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-22 23:28:12 +08:00
-/
module

public import CatLib.Modular.WZW.OddOrthogonal.Rows
public import CatLib.Modular.WZW.TypeBFusion

/-! # The vector fusion matrix as a graph of orthogonal diagrams -/

@[expose] public section
noncomputable section
namespace CatLib.WZW.TypeB
open DynkinType OrthogonalDiagram YoungDiagram
open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000
variable {n : ℕ} (hn : 2 ≤ n)
local notation "T" => B n hn
local notation "K" => 2*n+1
local notation "L" => Weight (T) (K)
local notation "U" => spinNode hn
local notation "i₀" => (⟨0,by omega⟩ : Fin n)
local notation "i₁" => (⟨1,by omega⟩ : Fin n)
local notation "V" => vector hn (k:=K) (by omega)
local notation "O" => Weight.vacuum (T) (K)
variable {a b : TensorWeight hn}
local notation "A" => Subtype.val (diagrams hn a)
local notation "B'" => Subtype.val (diagrams hn b)

theorem diagram_unit (e : a.val = O) : A = ⊥ := by
  apply le_bot_iff.mp
  rintro ⟨i,j⟩ h
  have f := (A).up_left_mem (Nat.zero_le i) (Nat.zero_le j) h
  have v := diagram_rows hn a (i₀)
  rw [e,show (O).degree = 0 by ext; simp [Weight.degree,Weight.vacuum],map_zero] at v
  have := mem_iff_lt_rowLen.mp f
  dsimp only at v
  omega

variable (a) in
theorem diagram_tail :
    a.val.val (U) ≠ 0 ↔ (A).colLen 0 = n := by
  have h : (a.val.val (U) : ℤ) = 2*((A).rowLen (U).val : ℤ) := by
    have h := diagram_rows hn a (U)
    rw [doubled_last] at h
    exact h
  have t := mem_iff_lt_rowLen (μ:=A) (i:=(U).val) (j:=0)
  rw [mem_iff_lt_colLen] at t
  have := (diagrams hn a).property.bound
  have := spinNode_last hn
  omega

variable (a) in
theorem diagram_zero (i : ℕ) (e : n ≤ i) : (A).rowLen i = 0 := by
  have := (diagrams hn a).property.bound
  have t := mem_iff_lt_rowLen (μ:=A) (i:=i) (j:=0)
  rw [mem_iff_lt_colLen] at t
  omega

theorem degree_of_box {x : ℕ × ℕ} (h : AddBox (A) (B') x) :
    ∃ i : Fin n, i.val = x.1 ∧ b.val.degree = a.val.degree + eps i := by
  have z : x.1 < n := by
    have := (diagrams hn b).property.bound
    have : x.1 < (B').colLen 0 := mem_iff_lt_colLen.mp
      ((B').up_left_mem (le_refl _) (Nat.zero_le x.2) h.top)
    omega
  let i := (⟨x.1,z⟩ : Fin n)
  refine ⟨i,rfl,?_⟩
  have eq (j : Fin n) : doubled j b.val.degree = doubled j (a.val.degree + eps i) := by
    rw [map_add,doubled_eps hn,diagram_rows hn a,diagram_rows hn b]
    by_cases e : j = i
    · subst j
      rw [ite_eq_left rfl]
      have := h.row
      dsimp only [i]
      omega
    rw [ite_eq_right e,h.other_row (show j.val ≠ x.1 from fun t => e (Fin.ext t)),add_zero]
  ext (j : Fin n)
  by_cases e : j.val+1 < n
  · let l : Fin n := ⟨j.val+1,e⟩
    have f := doubled_step b.val.degree j l rfl
    rw [eq,eq,doubled_step _ j l rfl] at f
    omega
  have := spinNode_last hn
  have f := eq (U)
  rw [doubled_last,doubled_last] at f
  rwa [show j = (U) by omega]

theorem box_of_degree (i : Fin n) (h : b.val.degree = a.val.degree + eps i) :
    AddBox (A) (B') (i.val,(A).rowLen i.val) := by
  refine ⟨by rw [mem_iff_lt_rowLen]; exact lt_irrefl _,?_⟩
  ext ⟨j,k⟩
  simp only [mem_cells,Finset.mem_insert,mem_iff_lt_rowLen,Prod.mk.injEq]
  by_cases z : j < n
  · let l : Fin n := ⟨j,z⟩
    have e := diagram_rows hn b l
    rw [h,map_add,diagram_rows hn a,doubled_eps hn] at e
    simp only [Fin.ext_iff,show l.val = j from rfl] at e
    by_cases u : j = i.val
    · subst j; rw [ite_eq_left rfl] at e; omega
    rw [ite_eq_right u] at e
    omega
  rw [diagram_zero hn a j (by omega),diagram_zero hn b j (by omega)]
  omega

variable (a b) in
theorem diagram_edge :
    (T).verlinde (K) (V) a.val b.val ≠ 0 ↔ ∃ u, Move n (A) (B') u := by
  by_cases e : b = a
  · subst b
    rw [vector_verlinde_self]
    constructor
    · intro h
      have f : a.val.val (U) ≠ 0 := by intro z; simp [z] at h
      exact ⟨0,.inr (.inr ⟨rfl,(diagram_tail hn a).mp f,rfl⟩)⟩
    rintro ⟨u,h⟩
    rcases h with ⟨x,h,_⟩|⟨x,h,_⟩|⟨_,h,_⟩
    · have := h.card; omega
    · have := h.card; omega
    rw [ite_eq_left ((diagram_tail hn a).mpr h)]
    exact one_ne_zero
  rw [vector_verlinde hn _ _ _ (fun h => e (Subtype.ext h))]
  have f : (B') ≠ (A) := fun h => e ((diagrams hn).injective (Subtype.ext h))
  split_ifs with h
  · refine iff_of_true one_ne_zero ?_
    obtain ⟨⟨s,i⟩,p⟩ := h
    cases s
    · have t : a.val.degree = b.val.degree + eps i := by
        rw [p,step,ite_eq_right (by simp),add_assoc,neg_add_cancel,add_zero]
      exact ⟨_,.inr (.inl ⟨_,box_of_degree hn i t,rfl⟩)⟩
    exact ⟨_,.inl ⟨_,box_of_degree hn i p,rfl⟩⟩
  refine iff_of_false (not_not.mpr rfl) ?_
  rintro ⟨u,v⟩
  rcases v with ⟨x,v,_⟩|⟨x,v,_⟩|⟨v,_⟩
  · obtain ⟨i,_,t⟩ := degree_of_box hn v
    exact h ⟨(true,i),t⟩
  · obtain ⟨i,_,t⟩ := degree_of_box hn v
    exact h ⟨(false,i),by rw [t,step,ite_eq_right (by simp),add_assoc,add_neg_cancel,add_zero]⟩
  exact f v.symm

end CatLib.WZW.TypeB
