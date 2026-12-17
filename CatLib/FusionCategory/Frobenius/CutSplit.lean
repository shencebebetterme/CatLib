/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-14 11:57:10 +08:00
-/
module

public import CatLib.FusionCategory.Frobenius.CutGroup
public import CatLib.FusionCategory.Frobenius.ProductSlices
public import Mathlib.GroupTheory.Subgroup.Centralizer
public import Mathlib.GroupTheory.NoncommCoprod

/-! # Concrete boundary subgroups obtained by separating an interval -/

@[expose] public section
noncomputable section
namespace CatLib.Frobenius.Disk.Cuts
open ArtinBraid Intervals Sphere BraidPadding ColoredBraid Boundary
open groupCohomology TwistQuotient
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 650000

variable {I : Type*} {n : ℕ} (r : ℕ) (w : Fin n → I) (a : GroupOn n)


def inner (S : Finset ℕ) (i j : ℕ) := S.filter (fun x => i ≤ x ∧ x ≤ j)

def outer (S : Finset ℕ) (i j : ℕ) := S.filter (fun x => x ≤ i ∨ j ≤ x)

theorem inner_le (S : Finset ℕ) (i j : ℕ) : inner S i j ⊆ S := Finset.filter_subset _ _
theorem outer_le (S : Finset ℕ) (i j : ℕ) : outer S i j ⊆ S := Finset.filter_subset _ _

variable {i j x y : ℕ}

theorem nested_loop (hi : i < j) (hx : x < y) (lo : i ≤ x) (up : y ≤ j) (hj : j ≤ n) :
    Commute (loop r w a i j) (loop r w a x y) := by
  have h : Commute (between n i j) (between n x y) := by
    apply Subtype.ext
    rw [Subgroup.coe_mul,Subgroup.coe_mul,between_val hi hj,between_val hx (by omega)]
    exact (nested (strand_artin n) _ _ _ _ (by omega) lo (by omega)).eq
  exact h.map _

theorem disjoint_loop (hi : i < j) (hx : x < y) (mid : j ≤ x) (hy : y ≤ n) :
    Commute (loop r w a i j) (loop r w a x y) := by
  have h : Commute (between n i j) (between n x y) := by
    apply Subtype.ext
    rw [Subgroup.coe_mul,Subgroup.coe_mul,between_val hi (by omega),between_val hx hy]
    exact (Intervals.disjoint (strand_artin n) _ _ _ _ (by omega) (by omega)).eq
  exact h.map _

variable (S : Finset ℕ) (ok : S ⊆ Finset.Icc 1 n) (i j : ℕ)
local notation "U" => moving r w a (inner S i j)
local notation "W" => moving r w a (outer S i j)

include ok in
theorem separated (u : U) (v : W) : Commute u.val v.val := by
  have h : W ≤ Subgroup.centralizer (U : Set _) := by
    rw [moving_le, moving,Subgroup.centralizer_closure]
    intro x hx y hy xy
    apply Subgroup.mem_centralizer_iff.mpr
    rintro g ⟨p,hp,q,hq,pq,rfl⟩
    obtain ⟨_,hp,hp'⟩ := Finset.mem_filter.mp hp
    obtain ⟨hq,hq',hu⟩ := Finset.mem_filter.mp hq
    obtain ⟨_,hx⟩ := Finset.mem_filter.mp hx
    obtain ⟨hy,hy'⟩ := Finset.mem_filter.mp hy
    have qn := (Finset.mem_Icc.mp (ok hq)).2
    have yn := (Finset.mem_Icc.mp (ok hy)).2
    by_cases e : y ≤ p
    · exact (disjoint_loop r w a xy pq e qn).symm.eq
    by_cases d : q ≤ x
    · exact (disjoint_loop r w a pq xy d yn).eq
    exact (nested_loop r w a xy pq (by omega) (by omega) yn).symm.eq
  exact Subgroup.mem_centralizer_iff.mp (h v.property) _ u.property

def glue (ok : S ⊆ Finset.Icc 1 n) : U × W →* Colored r w :=
  (U).subtype.noncommCoprod (W).subtype (separated r w a S ok i j)

variable {r w} {A : Rep.{0} ℂ (Colored r w)}

theorem boundary_trivial (b : cocycles₁ A)
    (ss : (pull A (glue r w a S i j ok)).ρ.IsSemisimpleRepresentation)
    (h₁ : TrivialAlong b (U).subtype) (h₂ : TrivialAlong b (W).subtype) :
    TrivialAlong b (glue r w a S i j ok) := by
  apply product_slices b _ ss
  · rwa [glue,MonoidHom.noncommCoprod_comp_inl]
  · rwa [glue,MonoidHom.noncommCoprod_comp_inr]

end CatLib.Frobenius.Disk.Cuts
