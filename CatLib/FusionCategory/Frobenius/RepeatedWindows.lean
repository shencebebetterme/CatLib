/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-16 00:06:56 +08:00
-/
module

public import Mathlib.Data.List.Lex
public import Mathlib.Algebra.BigOperators.Group.List.Basic
public import Mathlib.Data.Finset.Max
public import Mathlib.Data.Finset.Prod
public import Mathlib.Data.Finset.Image

/-! # Repeated windows and extremal words -/

@[expose] public section
noncomputable section
namespace CatLib.Frobenius.WordBound
open scoped Classical
variable {G : Type}

def window (l : List G) (k i : ℕ) := (l.drop i).take k

theorem repeat_prod [Group G] (l : List G) (p k m : ℕ)
    (same : l.take k = (l.drop p).take k) (size : p*(m-1) ≤ k) :
    (l.take (p*m)).prod = (l.take p).prod ^ m := by
  induction m with
  | zero => simp
  | succ m ih =>
    have le : p*m ≤ k := size
    have le' : p*(m-1) ≤ k := (Nat.mul_le_mul_left _ (Nat.sub_le _ _)).trans le
    have h := congrArg (List.take (p*m)) same
    simp only [List.take_take,min_eq_left le] at h
    rw [Nat.mul_succ,add_comm,List.take_add,List.prod_append,← h,ih le',pow_succ']

theorem slide {l : List G} {k i j : ℕ} (ij : i < j)
    (h : window l k i = window l k j) :
    (l.drop i).take k = ((l.drop i).drop (j-i)).take k := by
  rw [List.drop_drop,Nat.add_sub_of_le ij.le]
  exact h

private theorem suffix_lt [LinearOrder G] {a b : List G} (ab : a < b)
    (eq : a.length = b.length) (c : List G) : a ++ c < b ++ c := by
  change List.Lex (· < ·) a b at ab
  change List.Lex (· < ·) _ _
  induction ab with
  | nil => simp at eq
  | rel h => exact .rel h
  | cons h ih => exact .cons (ih (by simpa using eq))

theorem replace_lt [LinearOrder G] {a b : List G} (ab : a < b)
    (eq : a.length = b.length) (u v : List G) : u ++ a ++ v < u ++ b ++ v := by
  rw [List.append_assoc,List.append_assoc]
  exact List.Lex.append_left (· < ·) (suffix_lt ab eq v) u

def letters (s : Finset G) (l : List G) : Prop := ∀ x ∈ l, x ∈ s

theorem finite_words (s : Finset G) (n : ℕ) :
    ∃ T : Finset (List G), ∀ l, l ∈ T ↔ l.length = n ∧ letters s l := by
  induction n with
  | zero =>
    refine ⟨{[]},fun l => ?_⟩
    cases l <;> simp [letters]
  | succ n ih =>
    obtain ⟨T,hT⟩ := ih
    refine ⟨(s ×ˢ T).image (fun p => p.1 :: p.2),fun l => ?_⟩
    cases l <;> simp [letters,hT]
    grind [letters]

theorem extremal [LinearOrder G] {Γ : Type*} [LinearOrder Γ] (weight : List G → Γ)
    (s : Finset G) (w : List G) (hw : letters s w) :
    ∃ l : List G, l.length = w.length ∧ letters s l ∧ weight w ≤ weight l ∧
      ∀ z : List G, z.length = l.length → letters s z →
        weight z ≤ weight l ∧ (z < l → weight z < weight l) := by
  obtain ⟨T,hT⟩ := finite_words s w.length
  have mem := (hT w).mpr ⟨rfl,hw⟩
  obtain ⟨a,ha,max⟩ := T.exists_max_image weight ⟨w,mem⟩
  obtain ⟨l,hl,min⟩ := (T.filter fun x => weight x = weight a).exists_min_image id
    ⟨a,Finset.mem_filter.mpr ⟨ha,rfl⟩⟩
  obtain ⟨m,e⟩ := Finset.mem_filter.mp hl
  obtain ⟨len,sub⟩ := (hT l).mp m
  refine ⟨l,len,sub,(max w mem).trans_eq e.symm,fun z eq h => ?_⟩
  have mz := (hT z).mpr ⟨eq.trans len,h⟩
  rw [e]
  exact ⟨max _ mz,fun lt => (max _ mz).lt_of_ne fun he =>
    lt.not_ge (min z (Finset.mem_filter.mpr ⟨mz,he⟩))⟩

end CatLib.Frobenius.WordBound
