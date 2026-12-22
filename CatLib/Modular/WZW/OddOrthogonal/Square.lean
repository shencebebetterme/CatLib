/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-22 23:18:37 +08:00
-/
module

public import CatLib.Modular.WZW.OddOrthogonal.Diamond
public import CatLib.Modular.AlgebraicGaussSums

/-! # The vacuum, row and column in the square of the vector generator -/

@[expose] public section
noncomputable section
namespace CatLib.WZW.OrthogonalDiagram
open YoungDiagram CategoryTheory MonoidalCategory FusionCenter BraidTower TensorLink
open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000
variable {C : Type*} [Category.{0} C] [BraidedFusionCategory ℂ C]
local notation "L" => SimpleClass C
local notation "o" => fusionUnitClass (C:=C) ℂ
variable {n m : ℕ} {x i j k z : SimpleClass C} {a b c d : YoungDiagram}
variable {r : RibbonStructure C} {g : Graph n x} {w s : ℂ}

def single : YoungDiagram := ⟨{(0,0)},by
  intro a b le h
  obtain rfl : a = (0,0) := Finset.mem_singleton.mp h
  exact Finset.mem_singleton.mpr (show b = ⊥ from le_bot_iff.mp le)⟩

def rowTwo : YoungDiagram := ⟨{(0,1),(0,0)},by
  rintro ⟨i,j⟩ ⟨k,l⟩ ⟨h,u⟩ e
  change k ≤ i at h
  change l ≤ j at u
  change (i,j) ∈ ({(0,1),(0,0)} : Finset (ℕ × ℕ)) at e
  change (k,l) ∈ ({(0,1),(0,0)} : Finset (ℕ × ℕ))
  simp only [Finset.mem_insert,Finset.mem_singleton,Prod.mk.injEq] at e ⊢
  omega⟩

theorem first : AddBox ⊥ single (0,0) := ⟨notMem_bot _,rfl⟩
theorem second : AddBox single rowTwo (0,1) := ⟨by decide,rfl⟩
theorem third : AddBox single rowTwo.transpose (1,0) := by
  have h : single.transpose = single := by
    apply SetLike.ext
    rintro ⟨i,j⟩
    rw [mem_transpose]
    change (j,i) ∈ ({(0,0)} : Finset (ℕ × ℕ)) ↔ (i,j) ∈ ({(0,0)} : Finset (ℕ × ℕ))
    simp [and_comm]
  exact h ▸ second.transpose

theorem row_bounds (hn : 2 ≤ n) : Short n rowTwo ∧ Short n rowTwo.transpose := by
  have a : rowTwo.rowLen 0 = 2 := second.row.2
  have b : rowTwo.rowLen 1 = 0 := row_eq (by
    intro j
    change (1,j) ∈ ({(0,1),(0,0)} : Finset (ℕ × ℕ)) ↔ j < 0
    simp)
  have c : rowTwo.colLen 0 = 1 := (second.other_col (j:=0) (by decide)).trans first.col.2
  have d : rowTwo.colLen 1 = 1 := second.col.2
  have h : Fits n rowTwo := ⟨by omega,by omega⟩
  exact ⟨⟨h,by omega⟩,⟨h.transpose,by rw [colLen_transpose]; omega⟩⟩

theorem from_bot {u : ℤ} (hn : 2 ≤ n) (p : Move n ⊥ b u) :
    b = single ∧ u = n := by
  rcases p with ⟨x,h,rfl⟩|⟨x,h,_⟩|⟨_,h,_⟩
  · have t : (0,0) = x := (h.mem.mp
      (b.up_left_mem (Nat.zero_le x.1) (Nat.zero_le x.2) h.top)).resolve_right (notMem_bot _)
    subst x
    exact ⟨h.target first,by simp [content]⟩
  · exact (notMem_bot _ h.top).elim
  have : (⊥ : YoungDiagram).colLen 0 = 0 := first.col.1
  omega

theorem from_single {u : ℤ} (hn : 2 ≤ n) (p : Move n single b u) :
    b = ⊥ ∨ b = rowTwo ∨ b = rowTwo.transpose := by
  rcases p with ⟨⟨i,j⟩,h,rfl⟩|⟨x,h,_⟩|⟨_,h,_⟩
  · have test (x : ℕ × ℕ) (e : x < (i,j)) : x = (0,0) := Finset.mem_singleton.mp (h.minimal e)
    by_cases z : i = 0
    · subst i
      have f : j ≠ 0 := fun t => h.fresh (by rw [t]; exact first.top)
      have l : j = 1 := by
        by_contra k
        exact (by decide : (0,1) ≠ ((0,0) : ℕ × ℕ)) (test _ (lt_of_le_of_ne (show 0 ≤ 0 ∧ 1 ≤ j by omega) (by simp [Ne.symm k])))
      subst j
      exact .inr (.inl (h.target second))
    have s : j = 0 := by
      by_contra k
      exact (by decide : (0,1) ≠ ((0,0) : ℕ × ℕ)) (test _
        (lt_of_le_of_ne (show 0 ≤ i ∧ 1 ≤ j by omega) (by simp [Ne.symm z])))
    subst j
    have f : i = 1 := by
      by_contra k
      exact (by decide : (1,0) ≠ ((0,0) : ℕ × ℕ)) (test _
        (lt_of_le_of_ne (show 1 ≤ i ∧ 0 ≤ 0 by omega) (by simp [Ne.symm k])))
    subst i
    exact .inr (.inr (h.target third))
  · obtain rfl : x = (0,0) := Finset.mem_singleton.mp h.top
    exact .inl (h.source first)
  have : single.colLen 0 = 1 := first.col.2
  omega

namespace Graph

variable (g : Graph n x)

theorem vector : (g.shape 1 x).val = single := by
  have e := (fusionUnitClassRepIso ℂ (C:=C) ⊗ᵢ Iso.refl x.rep) ≪≫ (λ_ x.rep)
  obtain ⟨u,h⟩ := (g.edge 0 (o) x).mp ⟨e.symm.retract⟩
  rw [g.unit] at h
  exact (from_bot g.rank h).1

def row := (g.shape 2).symm ⟨rowTwo,(row_bounds g.rank).1⟩
def col := (g.shape 2).symm ⟨rowTwo.transpose,(row_bounds g.rank).2⟩

theorem left : Move n (g.shape 1 x).val (g.shape 2 g.row).val ((n : ℤ)+1) := by
  rw [g.vector,row,Equiv.apply_symm_apply]
  exact .inl ⟨_,second,by simp [content]⟩

theorem right : Move n (g.shape 1 x).val (g.shape 2 g.col).val ((n : ℤ)-1) := by
  rw [g.vector,col,Equiv.apply_symm_apply]
  exact .inl ⟨_,third,by simp [content]⟩

theorem support (i : L) : Edge x.rep x i ↔ i = (o) ∨ i = g.row ∨ i = g.col := by
  constructor
  · intro h
    obtain ⟨u,p⟩ := (g.edge 1 x i).mp h
    rw [g.vector] at p
    have vac : (g.shape 2 (o)).val = ⊥ := by rw [show g.shape 2 = _ from g.even 1,g.unit]
    rcases from_single g.rank p with e|e|e
    · exact .inl ((g.shape 2).injective (Subtype.ext (e.trans vac.symm)))
    · exact .inr (.inl (by apply (g.shape 2).injective; rw [row,Equiv.apply_symm_apply]; exact Subtype.ext e))
    exact .inr (.inr (by apply (g.shape 2).injective; rw [col,Equiv.apply_symm_apply]; exact Subtype.ext e))
  rintro (rfl|rfl|rfl)
  · exact g.returns
  · exact (g.edge 1 _ _).mpr ⟨_,g.left⟩
  exact (g.edge 1 _ _).mpr ⟨_,g.right⟩

end Graph

end CatLib.WZW.OrthogonalDiagram
