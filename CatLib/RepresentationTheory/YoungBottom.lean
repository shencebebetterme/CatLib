/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-12 18:37:19 +08:00
-/
module

public import CatLib.RepresentationTheory.YoungTail

/-! # Numbering the lower rows

A tableau of the tail identifies its labels with all the labels below
the first row. Tail permutations extend by fixing that row pointwise.
-/

@[expose] public section
noncomputable section
namespace CatLib.Specht
open Equiv YoungDiagram
variable {n : ℕ} (p : Nat.Partition n)
local notation "T" => tableau p
local notation "U" => tableau (tail p)
local notation "I" => Fin (depth p)

def bottom (i : I) : Fin n :=
  (T).symm ⟨((U).row i + 1,(U).col i),(mem_tail p _ _).mp (U i).property⟩

@[simp] theorem row_bottom (i : I) : (T).row (bottom p i) = (U).row i + 1 :=
  congrArg (fun x => x.val.1) ((T).apply_symm_apply _)

@[simp] theorem col_bottom (i : I) : (T).col (bottom p i) = (U).col i :=
  congrArg (fun x => x.val.2) ((T).apply_symm_apply _)

theorem bottom_injective : Function.Injective (bottom p) := by
  intro i j h
  apply (U).cell_injective
  have hr := congrArg (T).row h
  have hc := congrArg (T).col h
  rw [row_bottom,row_bottom] at hr
  rw [col_bottom,col_bottom] at hc
  exact Prod.ext (Nat.succ.inj hr) hc

theorem bottom_surjective (x : Fin n) (h : (T).row x ≠ 0) : ∃ i, bottom p i = x := by
  obtain ⟨a,ha⟩ := Nat.exists_eq_succ_of_ne_zero h
  change (T).row x = a+1 at ha
  have hm : (a+1,(T).col x) ∈ ofPartition p := by rw [← ha]; exact (T x).property
  obtain ⟨i,e⟩ := (U).surjective ⟨(a,(T).col x),(mem_tail p _ _).mpr hm⟩
  refine ⟨i,(T).cell_injective ?_⟩
  have r : (U).row i = a := congrArg (fun x => x.val.1) e
  have c : (U).col i = (T).col x := congrArg (fun x => x.val.2) e
  exact Prod.ext ((row_bottom p i).trans (by rw [r]; exact ha.symm)) ((col_bottom p i).trans c)

def bottomEquiv : I ≃ {x : Fin n // (T).row x ≠ 0} :=
  Equiv.ofBijective (fun i => ⟨bottom p i,by simp⟩)
    ⟨fun _ _ h => bottom_injective p (congrArg Subtype.val h),fun x => by
      obtain ⟨i,h⟩ := bottom_surjective p x x.property
      exact ⟨i,Subtype.ext h⟩⟩

def up (g : Perm (I)) : Perm (Fin n) := g.extendDomain (bottomEquiv p)

@[simp] theorem up_bottom (g : Perm (I)) (i : I) :
    up p g (bottom p i) = bottom p (g i) := Perm.extendDomain_apply_image _ (bottomEquiv p) _

theorem up_first (g : Perm (I)) {x : Fin n} (h : (T).row x = 0) : up p g x = x :=
  Perm.extendDomain_apply_not_subtype _ _ (not_not.mpr h)

theorem up_row (g : (U).rows) : up p g.val ∈ (T).rows := by
  intro x
  by_cases h : (T).row x = 0
  · rw [up_first _ _ h]
  obtain ⟨i,rfl⟩ := bottom_surjective p x h
  rw [up_bottom,row_bottom,row_bottom,g.property i]

theorem up_col (g : (U).columns) : up p g.val ∈ (T).columns := by
  intro x
  by_cases h : (T).row x = 0
  · rw [up_first _ _ h]
  obtain ⟨i,rfl⟩ := bottom_surjective p x h
  rw [up_bottom,col_bottom,col_bottom,g.property i]

theorem down_row (g : (T).rows) : ∃ u : (U).rows, ∀ i, g.val (bottom p i) = bottom p (u.val i) := by
  choose f hf using fun i => bottom_surjective p (g.val (bottom p i)) (by rw [g.property]; simp)
  have inj : Function.Injective f := fun i j e =>
    bottom_injective p (g.val.injective ((hf i).symm.trans ((congrArg _ e).trans (hf j))))
  let u := Equiv.ofBijective f ((Fintype.bijective_iff_injective_and_card f).mpr ⟨inj,rfl⟩)
  have hu : u ∈ (U).rows := by
    intro i
    apply Nat.succ.inj
    change (U).row (f i) + 1 = (U).row i + 1
    rw [← row_bottom,← row_bottom,hf,g.property]
  exact ⟨⟨u,hu⟩,fun i => (hf i).symm⟩

/-- A column permutation mapping the lower cells by `g` already fixes
every cell in the first row. -/
theorem col_unique (c : (T).columns) (g : Perm (I))
    (h : ∀ i, c.val (bottom p i) = bottom p (g i)) :
    g ∈ (U).columns ∧ c.val = up p g := by
  constructor
  · intro i
    rw [← col_bottom,← col_bottom,← h,c.property]
  apply Perm.ext
  intro x
  by_cases hx : (T).row x = 0
  · have he : (T).row (c.val x) = 0 := by
      by_contra ne
      obtain ⟨j,hj⟩ := bottom_surjective p _ ne
      obtain ⟨i,rfl⟩ := g.surjective j
      have eq := c.val.injective ((h i).trans hj)
      rw [← eq,row_bottom] at hx
      omega
    rw [up_first p g hx]
    exact (T).cell_injective (Prod.ext (he.trans hx.symm) (c.property x))
  obtain ⟨i,rfl⟩ := bottom_surjective p x hx
  rw [up_bottom,h]

theorem bottom_word (x : I → Fin n) (inj : Function.Injective x) (h : ∀ i, (T).row (x i) ≠ 0) :
    ∃ g : Perm (I), x = bottom p ∘ g := by
  choose f hf using fun i => bottom_surjective p _ (h i)
  have hi : Function.Injective f := fun i j e =>
    inj ((hf i).symm.trans ((congrArg _ e).trans (hf j)))
  exact ⟨Equiv.ofBijective _ ((Fintype.bijective_iff_injective_and_card f).mpr ⟨hi,rfl⟩),
    funext fun i => (hf i).symm⟩

end CatLib.Specht
