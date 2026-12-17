/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-16 00:08:14 +08:00
-/
module

public import CatLib.FusionCategory.Frobenius.RepeatedWindows
public import Mathlib.RingTheory.Valuation.LocalSubring
public import Mathlib.LinearAlgebra.Eigenspace.Charpoly
public import Mathlib.FieldTheory.IsAlgClosed.Basic
public import Mathlib.Analysis.Complex.Polynomial.Basic
public import Mathlib.LinearAlgebra.Trace

/-! # Two valuation estimates for words in matrices

Distinct windows of an extremal word give linearly independent matrices.
Cayley–Hamilton controls repetitions of a block with integral spectrum.
-/

@[expose] public section
noncomputable section
namespace CatLib.Frobenius.WordBound
open Module Polynomial
open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 600000

variable {E : Type} [AddCommGroup E] [Module ℂ E] (A : ValuationSubring ℂ)
local notation "v" => A.valuation

/-- The leading term of a relation would be unique after evaluating
at the functional associated with its last maximal coefficient. -/
theorem independent {ι α : Type} [Fintype ι] [LinearOrder α]
    (key : ι → α) (inj : Function.Injective key) (X : ι → E) (f : ι → E →ₗ[ℂ] ℂ)
    (diag : ∀ i, 0 < v (f i (X i)))
    (bound : ∀ i j, v (f i (X j)) ≤ v (f i (X i)))
    (strict : ∀ i j, key j < key i → v (f i (X j)) < v (f i (X i))) :
    LinearIndependent ℂ X := by
  rw [Fintype.linearIndependent_iff]
  intro c eq k
  by_contra nk
  obtain ⟨a,_,ma⟩ := Finset.univ.exists_max_image (fun i => v (c i)) ⟨k,Finset.mem_univ _⟩
  obtain ⟨i,hi,mi⟩ := (Finset.univ.filter fun i => v (c i) = v (c a)).exists_max_image key
    ⟨a,Finset.mem_filter.mpr ⟨Finset.mem_univ _,rfl⟩⟩
  have e := (Finset.mem_filter.mp hi).2
  have pos : 0 < v (c i) := (lt_of_lt_of_le (zero_lt_iff.mpr (A.valuation.ne_zero_iff.mpr nk))
    (ma k (Finset.mem_univ _))).trans_eq e.symm
  have top := A.valuation.map_sum_eq_of_lt (f := fun j => c j * f i (X j)) (Finset.mem_univ i) (by
    intro j hj
    have ne : j ≠ i := by simpa using (Finset.mem_sdiff.mp hj).2
    rw [map_mul,map_mul]
    rcases ((ma j (Finset.mem_univ _)).trans_eq e.symm).eq_or_lt with h|h
    · rw [h]
      exact mul_lt_mul_of_pos_left (strict i j
        ((mi j (Finset.mem_filter.mpr ⟨Finset.mem_univ _,h.trans e⟩)).lt_of_ne
          (fun t => ne (inj t)))) pos
    exact (mul_le_mul_of_nonneg_left (bound i j) zero_le).trans_lt (mul_lt_mul_of_pos_right h (diag i)))
  have z := congrArg (f i) eq
  simp only [map_sum,map_smul,smul_eq_mul,map_zero] at z
  rw [z,map_zero,map_mul] at top
  exact (mul_pos pos (diag i)).ne top

variable {V : Type} [AddCommGroup V] [Module ℂ V]
local notation "M" => End ℂ V

private theorem roots_bound (T : M) (f : M →ₗ[ℂ] ℂ) (s : Multiset ℂ)
    (small : ∀ x ∈ s, v x ≤ 1)
    (prev : ∀ i < s.card, v (f (T^i)) ≤ 1)
    (last : f (aeval T (s.map (fun x => X - C x)).prod) = 0) :
    v (f (T^s.card)) ≤ 1 := by
  induction s using Multiset.induction_on generalizing f with
  | empty =>
    simp only [Multiset.map_zero,Multiset.prod_zero,map_one] at last
    simp [last]
  | @cons x s ih =>
    let g := f.comp (LinearMap.mulLeft ℂ (T - algebraMap ℂ M x))
    have eval (i : ℕ) : g (T^i) = f (T^(i+1)) - x * f (T^i) := by
      change f ((T - algebraMap ℂ M x) * T^i) = _
      rw [sub_mul,← pow_succ',Algebra.algebraMap_eq_smul_one,smul_mul_assoc,one_mul,
        map_sub,map_smul,smul_eq_mul]
    rw [Multiset.card_cons] at prev ⊢
    have scale (i : ℕ) (hi : i ≤ s.card) : v (x * f (T^i)) ≤ 1 := by
      rw [map_mul]
      exact mul_le_one' (small _ (Multiset.mem_cons_self _ _)) (prev i (by omega))
    have step : v (g (T^s.card)) ≤ 1 := by
      apply ih g (fun y h => small _ (Multiset.mem_cons_of_mem h))
      · intro i hi
        rw [eval]
        exact A.valuation.map_sub_le (prev _ (by omega)) (scale i hi.le)
      rw [Multiset.map_cons,Multiset.prod_cons,map_mul (aeval (R := ℂ) T),map_sub (aeval (R := ℂ) T),aeval_X,
        aeval_C] at last
      exact last
    rw [eval] at step
    simpa using A.valuation.map_add_le step (scale _ le_rfl)

theorem power_bound [FiniteDimensional ℂ V] (T : M) (f : M →ₗ[ℂ] ℂ)
    (small : ∀ x, T.HasEigenvalue x → v x ≤ 1)
    (prev : ∀ i < finrank ℂ V, v (f (T^i)) ≤ 1) :
    v (f (T^(finrank ℂ V))) ≤ 1 := by
  have sp := IsAlgClosed.splits T.charpoly
  have card : finrank ℂ V = T.charpoly.roots.card := by
    rw [← sp.natDegree_eq_card_roots,LinearMap.charpoly_natDegree]
  rw [card] at prev ⊢
  apply roots_bound A T f _ _ prev
  · rw [← sp.eq_prod_roots_of_monic T.charpoly_monic,T.aeval_self_charpoly]
    simp
  exact fun x hx => small x ((T.hasEigenvalue_iff_isRoot_charpoly x).mpr
    ((mem_roots T.charpoly_monic.ne_zero).mp hx))

end CatLib.Frobenius.WordBound
