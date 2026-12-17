/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-07 16:48:57 +08:00
-/
module

public import CatLib.FusionRing.BasedExamples

/-! # Units in positive rings and duality on positive modules (EGNO §§3.1, 3.4) -/

@[expose] public section

namespace CatLib

open scoped BigOperators Classical

variable {ι A κ M : Type*} [Ring A]

/-- EGNO 3.1.4 in its corrected generality. The coordinates of the identity of
a positive ring are zero or one, even for an infinite basis without duality. -/
theorem PositiveBasis.unit_coeff_eq_one (B : PositiveBasis ι A) (k : ι)
    (hk : B.basis.repr 1 k ≠ 0) : B.basis.repr 1 k = 1 := by
  classical
  by_contra hne
  have big : 2 ≤ B.basis.repr 1 k := by
    have := B.one_nonneg k
    omega
  have vanishes (j l : ι) : B.coeff k j l = 0 := by
    let L := (B.basis.coord l).comp (LinearMap.mulRight ℤ (B.basis j))
    have expansion : L 1 = ∑ i ∈ (B.basis.repr 1).support,
        B.basis.repr 1 i * B.coeff i j l := by
      conv => lhs; rw [← B.basis.linearCombination_repr 1, Finsupp.linearCombination_apply,
        Finsupp.sum, map_sum]
      simp only [map_smul, smul_eq_mul]
      rfl
    have bound : L 1 ≤ 1 := by
      change B.basis.repr (1 * B.basis j) l ≤ 1
      simp only [one_mul, Module.Basis.repr_self, Finsupp.single_apply]
      split <;> decide
    rw [expansion] at bound
    have le := Finset.single_le_sum (f := fun i => B.basis.repr 1 i * B.coeff i j l)
      (fun i _ => _root_.mul_nonneg (B.one_nonneg i) (B.mul_nonneg i j l))
      (Finsupp.mem_support_iff.mpr hk)
    by_contra hpos
    have hc : 1 ≤ B.coeff k j l := by
      have hcoeff : 0 ≤ B.coeff k j l := B.mul_nonneg k j l
      omega
    have := mul_le_mul_of_nonneg_left hc (B.one_nonneg k)
    omega
  have zeroLeft : LinearMap.mulLeft ℤ (B.basis k) = 0 := by
    apply B.basis.ext
    intro j
    apply B.basis.repr.injective
    ext l
    exact (vanishes j l).trans (by simp)
  have h := LinearMap.congr_fun zeroLeft 1
  have bk : B.basis k = 0 := by simpa using h
  exact B.basis.ne_zero k bk

variable [AddCommGroup M] [Module A M] {B : BasedRingData ι A}

/-- The omitted definition in EGNO §3.4, given entrywise to allow infinite bases.
On a based positive module the action of the adjoint is the transpose action. -/
def PositiveModuleBasis.IsBased (N : PositiveModuleBasis B.toPositiveBasis κ M) : Prop :=
  ∀ (a : A) (j l : κ),
    N.basis.repr ((B.anti a).unop • N.basis j) l = N.basis.repr (a • N.basis l) j

/-- A subset of a positive module basis spans a submodule when every action
arrow starting in that subset stays in it. -/
def PositiveModuleBasis.IsStable {R : PositiveBasis ι A} (N : PositiveModuleBasis R κ M)
    (s : Set κ) : Prop :=
  ∀ i j, j ∈ s → ∀ l, N.basis.repr (R.basis i • N.basis j) l ≠ 0 → l ∈ s

/-- A positive module is indecomposable in its given basis when that basis
admits no partition into two nonempty stable subsets. -/
def PositiveModuleBasis.IsIndecomposable {R : PositiveBasis ι A}
    (N : PositiveModuleBasis R κ M) : Prop :=
  ∀ s : Set κ, s.Nonempty → N.IsStable s → N.IsStable sᶜ → s = Set.univ

/-- Duality reverses each action arrow, so the complement of a stable subset
of a based module is stable as well. -/
theorem PositiveModuleBasis.IsBased.stable_compl {N : PositiveModuleBasis B.toPositiveBasis κ M}
    (h : IsBased (B := B) N) {s : Set κ} (hs : N.IsStable s) : N.IsStable sᶜ := by
  intro i j hj l edge hl
  apply hj
  apply hs (B.dual i) l hl j
  rw [← B.anti_basis, h (B.basis i) l j]
  exact edge

/-- Corrected Exercise 3.4.3(i), for an arbitrary-rank based positive module. -/
theorem PositiveModuleBasis.irreducible_iff_indecomposable
    (N : PositiveModuleBasis B.toPositiveBasis κ M) (h : IsBased (B := B) N) :
    N.IsIrreducible ↔ N.IsIndecomposable :=
  ⟨fun hi s hn hs _ => hi s hn hs, fun hi s hn hs => hi s hn hs (h.stable_compl hs)⟩

end CatLib
