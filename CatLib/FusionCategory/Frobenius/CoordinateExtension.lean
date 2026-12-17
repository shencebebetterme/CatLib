/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-13 21:25:33 +08:00
-/
module

public import Mathlib.Algebra.Order.Ring.IsNonarchimedean
public import Mathlib.Algebra.Order.AbsoluteValue.Basic
public import Mathlib.Basic.NNReal.Basic
public import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

/-! # Norm-preserving extension of coordinate functionals

In the setting of §7, an orthonormal basis of a word Hom space provides a
norming coordinate for each nonzero vector. Successively clearing those
coordinates gives a basis of any subspace and contractive extensions of
its coefficient functionals to the whole space.
-/

@[expose] public section
noncomputable section
namespace CatLib.Frobenius
open Module
open scoped NNReal Classical

variable {k V W ι : Type*} [Field k] [AddCommGroup V] [Module k V]
    [AddCommGroup W] [Module k W] [Module.Finite k W] [Fintype ι]
    (v : AbsoluteValue k ℝ≥0) (hv : IsNonarchimedean v)
    (q : V → ℝ≥0) (b : Basis ι k V)
    (hb : ∀ y, q y = Finset.univ.sup fun i => v (b.repr y i))

namespace CoordinateExtension

include hb

theorem coord_le (i : ι) (y : V) : v (b.coord i y) ≤ q y := by
  rw [hb]
  exact Finset.le_sup (f := fun i => v (b.repr y i)) (Finset.mem_univ i)

theorem norm_zero : q 0 = 0 := by simp [hb]

theorem norm_pos (y : V) (hy : y ≠ 0) : 0 < q y := by
  by_contra! h
  apply hy
  apply b.ext_elem
  intro i
  rw [map_zero, Finsupp.zero_apply]
  exact v.eq_zero.mp (nonpos_iff_eq_zero.mp ((coord_le v q b hb i y).trans h))

theorem norm_smul (c : k) (y : V) : q (c • y) ≤ v c * q y := by
  rw [hb (c • y)]
  apply Finset.sup_le
  intro i _
  rw [map_smul, Finsupp.smul_apply, smul_eq_mul, map_mul]
  exact mul_le_mul_right (coord_le v q b hb i y) _

include hv in
theorem norm_add (x y : V) : q (x + y) ≤ max (q x) (q y) := by
  rw [hb (x + y)]
  apply Finset.sup_le
  intro i _
  rw [map_add, Finsupp.add_apply]
  exact (hv _ _).trans (max_le_max (coord_le v q b hb i x) (coord_le v q b hb i y))

theorem pivot (y : V) (hy : y ≠ 0) :
    ∃ c : V →ₗ[k] k, v (c y) = q y ∧ ∀ x, v (c x) ≤ q x := by
  have he : (Finset.univ : Finset ι).Nonempty := by
    by_contra h
    apply hy
    rw [← b.sum_repr y, Finset.not_nonempty_iff_eq_empty.mp h, Finset.sum_empty]
  obtain ⟨i, _, hi⟩ := Finset.exists_mem_eq_sup _ he (fun i => v (b.repr y i))
  exact ⟨b.coord i, hi.symm.trans (hb y).symm, coord_le v q b hb i⟩

include hv
variable (j : W →ₗ[k] V) (hj : Function.Injective j)
include hj

omit [Module.Finite k W] in
/-- Normalize a pivot and clear its coordinate by a contraction of the ambient space. -/
theorem eliminate (S : Submodule k W) (hS : S ≠ ⊥) :
    ∃ (u : W) (c : V →ₗ[k] k), u ∈ S ∧ c (j u) = 1 ∧ q (j u) ≤ 1 ∧
      (∀ y, v (c y) ≤ q y) ∧ ∀ y, q (y - c y • j u) ≤ q y := by
  obtain ⟨w, hw, hn⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hS
  have hjw : j w ≠ 0 := fun h => hn (hj (h.trans (map_zero j).symm))
  obtain ⟨c, hc, hbound⟩ := pivot v q b hb _ hjw
  have hc0 : c (j w) ≠ 0 := v.pos_iff.mp (hc.symm ▸ norm_pos v q b hb _ hjw)
  let u := (c (j w))⁻¹ • w
  have hu : q (j u) ≤ 1 := by
    rw [show j u = (c (j w))⁻¹ • j w by exact map_smul j _ _]
    refine (norm_smul v q b hb _ _).trans_eq ?_
    rw [← hc, ← map_mul, inv_mul_cancel₀ hc0, map_one]
  refine ⟨u, c, S.smul_mem _ hw, ?_, hu, hbound, ?_⟩
  · simp [u, hc0]
  · intro y
    rw [sub_eq_add_neg, ← neg_smul]
    refine (norm_add v hv q b hb _ _).trans (max_le le_rfl ?_)
    have hneg : v (-c y) = v (c y) := by
      apply (sq_eq_sq₀ (by positivity) (by positivity)).mp
      rw [← map_pow, neg_sq, map_pow]
    refine (norm_smul v q b hb _ _).trans ?_
    rw [hneg]
    exact (mul_le_mul' (hbound y) hu).trans_eq (mul_one _)

/-- Elimination inside a subspace yields dual coordinates defined on all of `V`. -/
theorem family (S : Submodule k W) :
    ∃ (n : ℕ) (a : Fin n → W) (c : Fin n → V →ₗ[k] k),
      (∀ i, a i ∈ S) ∧ (∀ i, q (j (a i)) ≤ 1) ∧ (∀ i y, v (c i y) ≤ q y) ∧
      (∀ i l, c i (j (a l)) = if i = l then 1 else 0) ∧
      ∀ x ∈ S, ∑ i, c i (j x) • a i = x := by
  induction S using WellFounded.induction (measure (fun S : Submodule k W => finrank k S)).wf with
  | h S ih =>
    by_cases hS : S = ⊥
    · subst S
      exact ⟨0, Fin.elim0, Fin.elim0, fun i => Fin.elim0 i, fun i => Fin.elim0 i,
        fun i => Fin.elim0 i, fun i => Fin.elim0 i, by simp⟩
    obtain ⟨u, f, hu, hf, hqu, hbf, hcut⟩ := eliminate v hv q b hb j hj S hS
    let T := S ⊓ LinearMap.ker (f.comp j)
    have hT : T < S := by
      refine lt_of_le_of_ne inf_le_left ?_
      intro he
      have h : u ∈ T := he.symm ▸ hu
      have h' : f (j u) = 0 := h.2
      exact one_ne_zero (hf.symm.trans h')
    obtain ⟨n, a, c, ha, hqa, hbc, hca, hsum⟩ :=
      ih T (Submodule.finrank_lt_finrank_of_lt hT)
    let P : V →ₗ[k] V := LinearMap.id - f.smulRight (j u)
    have hP (y : V) : P y = y - f y • j u := rfl
    have hfa (i) : f (j (a i)) = 0 := (ha i).2
    refine ⟨n + 1, Fin.cons u a, Fin.cons f (fun i => (c i).comp P), ?_, ?_, ?_, ?_, ?_⟩
    · exact Fin.cases hu (fun i => (ha i).1)
    · exact Fin.cases hqu hqa
    · exact Fin.cases hbf (fun i y => (hbc i (P y)).trans (hcut y))
    · intro i l
      cases i using Fin.cases <;> cases l using Fin.cases <;>
        simp [hf, hfa, hP, hca, Ne.symm (Fin.succ_ne_zero _)]
    · intro x hx
      have ht : x - f (j x) • u ∈ T := by
        refine ⟨S.sub_mem hx (S.smul_mem _ hu), ?_⟩
        simp [hf]
      have he : P (j x) = j (x - f (j x) • u) := by simp [hP]
      simp only [Fin.sum_univ_succ, Fin.cons_zero, Fin.cons_succ, LinearMap.comp_apply, he]
      rw [hsum _ ht, add_sub_cancel]

end CoordinateExtension

open CoordinateExtension
variable (j : W →ₗ[k] V) (hj : Function.Injective j)
include hv hb

theorem CoordinateExtension.norm_sum_le {α : Type*} (s : Finset α) (f : α → V)
    (r : ℝ≥0) (h : ∀ i, q (f i) ≤ r) : q (∑ i ∈ s, f i) ≤ r := by
  induction s using Finset.induction_on with
  | empty => simp [norm_zero v q b hb]
  | @insert i s hi ih =>
    rw [Finset.sum_insert hi]
    exact (norm_add v hv q b hb _ _).trans (max_le (h i) ih)

include hj

/-- A linear retraction onto the injected subspace, with no norm loss. -/
theorem retraction_on_orthonormal :
    ∃ R : V →ₗ[k] W, (∀ x, R (j x) = x) ∧ ∀ y, q (j (R y)) ≤ q y := by
  obtain ⟨n, a, c, _, hqa, hbc, _, hsum⟩ := family v hv q b hb j hj ⊤
  refine ⟨∑ i, (c i).smulRight (a i), ?_, ?_⟩
  · intro x
    simp only [LinearMap.sum_apply, LinearMap.smulRight_apply]
    exact hsum x Submodule.mem_top
  · intro y
    simp only [LinearMap.sum_apply, LinearMap.smulRight_apply, map_sum, map_smul]
    apply norm_sum_le v hv q b hb
    intro i
    exact (norm_smul v q b hb _ _).trans
      ((mul_le_mul' (hbc i y) (hqa i)).trans_eq (mul_one _))

/-- Extend a bounded linear functional along a linear embedding. -/
theorem extend_on_orthonormal (L : W →ₗ[k] k) (hL : ∀ x, v (L x) ≤ q (j x)) :
    ∃ M : V →ₗ[k] k, (∀ x, M (j x) = L x) ∧ ∀ y, v (M y) ≤ q y := by
  obtain ⟨R, hR, hq⟩ := retraction_on_orthonormal v hv q b hb j hj
  exact ⟨L.comp R, fun x => congrArg L (hR x), fun y => (hL (R y)).trans (hq y)⟩

/-- The restriction of an orthonormal norm has an orthonormal basis. -/
theorem orthonormal_of_injective :
    ∃ (n : ℕ) (a : Basis (Fin n) k W), ∀ x, q (j x) = Finset.univ.sup fun i => v (a.repr x i) := by
  obtain ⟨n, a, c, _, hqa, hbc, hca, hsum⟩ := family v hv q b hb j hj ⊤
  have hi : LinearIndependent k a := by
    rw [Fintype.linearIndependent_iff]
    intro f hf i
    have h := congrArg (fun t => c i (j t)) hf
    simpa only [map_sum, map_smul, hca, smul_eq_mul, mul_ite, mul_one, mul_zero,
      Finset.sum_ite_eq, Finset.mem_univ, ite_true, map_zero] using h
  have hs : ⊤ ≤ Submodule.span k (Set.range a) := by
    intro x _
    rw [← hsum x Submodule.mem_top]
    apply Submodule.sum_mem
    exact fun i _ => Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_range_self i))
  let B := Basis.mk hi hs
  have hB (i : Fin n) : B i = a i := Basis.mk_apply hi hs i
  have hcoord (i : Fin n) : B.coord i = (c i).comp j := by
    apply B.ext
    intro l
    rw [Basis.coord_apply, Basis.repr_self, Finsupp.single_apply, LinearMap.comp_apply]
    rw [hB, hca]
    by_cases h : i = l
    · subst l; simp
    · simp [h, Ne.symm h]
  refine ⟨n, B, fun x => le_antisymm ?_ ?_⟩
  · conv_lhs => rw [← B.sum_repr x, map_sum]
    apply norm_sum_le v hv q b hb
    intro i
    rw [map_smul, hB]
    refine (norm_smul v q b hb _ _).trans ?_
    exact ((mul_le_mul_right (hqa i) _).trans_eq (mul_one _)).trans
      (Finset.le_sup (f := fun i => v (B.repr x i)) (Finset.mem_univ i))
  · apply Finset.sup_le
    intro i _
    rw [← Basis.coord_apply, hcoord]
    exact hbc i _

end CatLib.Frobenius
