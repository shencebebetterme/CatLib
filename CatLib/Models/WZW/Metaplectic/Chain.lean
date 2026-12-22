/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-22 18:31:13 +08:00
-/
module

public import CatLib.Models.WZW.Metaplectic.Mass

/-! # The chain of two-dimensional orthogonal labels at level two -/

@[expose] public section
noncomputable section
namespace CatLib.WZW.Metaplectic
open CategoryTheory DynkinType Finset
open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxHeartbeats 160000
set_option maxHeartbeats 1600000

variable {t : DynkinType} {k m : ℕ}
local notation "L" => Weight t k
local notation "O" => Weight.vacuum t k
local notation "χ" => characterBasis t k

/-- The interior labels lie on a path. At the left endpoint there
are two exceptional neighbours. At the right endpoint there are
either two exceptional neighbours or a loop. -/
structure Chain (v : L) (γ : ℕ → L) (m : ℕ) where
  block : ℕ → Finset (L)
  start : γ 1 = v
  two : v.qdim = 2
  pos : 1 ≤ m
  first : mass (block 0) = 2
  last : block (m+1) = block m ∨ mass (block (m+1)) = 2
  inner : ∀ i, 1 ≤ i → i ≤ m → block i = {γ i}
  apart : ∀ i, 1 ≤ i → i ≤ m → Disjoint (block (i-1)) (block (i+1))
  left : ∀ i, 1 ≤ i → i ≤ m → Hits v (γ i) (block (i-1))
  right : ∀ i, 1 ≤ i → i ≤ m → Hits v (γ i) (block (i+1))

namespace Chain
variable {v : Weight t k} {γ : ℕ → Weight t k}
  (p : Chain v γ m)

theorem dim (i : ℕ) (lo : 1 ≤ i) (hi : i ≤ m) : mass (p.block i) = (γ i).qdim := by
  simp [p.inner i lo hi,mass]

theorem mass_eq : ∀ i, i ≤ m+1 → mass (p.block i) = 2 := by
  apply chain_constant (fun i => mass (p.block i)) p.first
  · rw [p.dim 1 le_rfl p.pos,p.start,p.two]
  · intro i lo hi
    have h := ((p.left i lo hi).union (p.right i lo hi)).le
    rw [p.two,← p.dim i lo hi] at h
    exact (sum_union (p.apart i lo hi) (f := Weight.qdim)).symm.le.trans h
  exact p.last.imp_left (congrArg mass)

include p in
theorem dimension (i : ℕ) (lo : 1 ≤ i) (hi : i ≤ m) : (γ i).qdim = 2 :=
  (p.dim i lo hi).symm.trans (p.mass_eq i (by omega))

theorem saturated (i : ℕ) (lo : 1 ≤ i) (hi : i ≤ m) :
    mass (p.block (i-1) ∪ p.block (i+1)) = v.qdim * (γ i).qdim := by
  rw [p.two,p.dimension i lo hi,mass,sum_union (p.apart i lo hi)]
  change mass _ + mass _ = _
  rw [p.mass_eq _ (by omega),p.mass_eq _ (by omega)]
  norm_num

theorem row (i : ℕ) (lo : 1 ≤ i) (hi : i ≤ m) (x : L) :
    mult v (γ i) x = if x ∈ p.block (i-1) ∪ p.block (i+1) then 1 else 0 :=
  ((p.left i lo hi).union (p.right i lo hi)).exact_row (p.saturated i lo hi) x

def value (i : ℕ) (x : L) := ∑ a ∈ p.block i, (χ) a x

theorem value_eq (i : ℕ) (lo : 1 ≤ i) (hi : i ≤ m) (x : L) :
    p.value i x = (χ) (γ i) x := by simp [value,p.inner i lo hi]

theorem recurrence (i : ℕ) (lo : 1 ≤ i) (hi : i ≤ m) (x : L) :
    (χ) v x * p.value i x = p.value (i-1) x + p.value (i+1) x := by
  rw [p.value_eq i lo hi,
    ((p.left i lo hi).union (p.right i lo hi)).character (p.saturated i lo hi) x,
    sum_union (p.apart i lo hi)]
  rfl

theorem powers (x : L) (z : ℂ) (nz : z ≠ 0) (u : p.value 0 x = 2)
    (f : (χ) v x = z + z⁻¹) (i : ℕ) (hi : i ≤ m+1) :
    p.value i x = z^i + (z^i)⁻¹ := by
  induction i using Nat.twoStepInduction with
  | zero => rw [u]; norm_num
  | one => rw [p.value_eq 1 le_rfl p.pos,p.start,f,pow_one]
  | more i h₀ h₁ =>
    have e := p.recurrence (i+1) (by omega) (by omega) x
    rw [Nat.add_sub_cancel,h₀ (by omega),h₁ (by omega),f] at e
    rw [eq_sub_of_add_eq' e.symm,pow_succ,pow_succ]
    field_simp
    ring

end Chain
end CatLib.WZW.Metaplectic
