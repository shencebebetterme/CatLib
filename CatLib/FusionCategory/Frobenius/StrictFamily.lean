/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-16 01:26:53 +08:00
-/
module

public import CatLib.FusionCategory.Frobenius.SingleEquation

/-! # A strict dimension bound for local primitives

Each retained index has a twist to an omitted index that sees its
vector. This proves linear independence. If those vectors formed a
basis, a twist between two retained indices could not move either
vector occurring in the expansion of an omitted vector.
-/

@[expose] public section
noncomputable section
namespace CatLib.Frobenius.Boundary
open Module
open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000

variable {α E κ : Type} [Fintype κ] [AddCommGroup E] [Module ℂ E]
    [FiniteDimensional ℂ E] {v : α → E} {F : α → α → End ℂ E}

theorem strict_family (t : κ → α) (inj : Function.Injective t)
    (support : ∀ i j k, k ≠ i → k ≠ j → F i j (v k) = 0)
    (laws : PairLaws F) (p : α) (out : p ∉ Set.range t) (nz : v p ≠ 0)
    (outer : ∀ i, ∃ x ∉ Set.range t, F (t i) x (v (t i)) ≠ 0)
    (inner : ∀ i, ∃ j, F (t i) (t j) (v (t i)) ≠ 0) :
    Fintype.card κ < finrank ℂ E := by
  choose x off hit using outer
  let A (i : κ) := F (t i) (x i)
  have coord (i : κ) (c : κ → ℂ) :
      A i (∑ k, c k • v (t k)) = c i • A i (v (t i)) := by
    rw [map_sum,Finset.sum_eq_single i,map_smul]
    · intro k _ ne
      rw [map_smul,show A i (v (t k)) = 0 from support _ _ _ (inj.ne ne)
        (fun e => off i ⟨k,e⟩),smul_zero]
    simp
  have independent : LinearIndependent ℂ (v ∘ t) := by
    rw [Fintype.linearIndependent_iff]
    intro c e i
    have a := coord i c
    change ∑ k, c k • v (t k) = 0 at e
    rw [e,map_zero] at a
    exact (smul_eq_zero.mp a.symm).resolve_right (hit i)
  refine lt_of_le_of_ne independent.fintype_card_le_finrank ?_
  intro eq
  have expand (w : E) : ∃ c : κ → ℂ, ∑ k, c k • v (t k) = w := by
    apply (Submodule.mem_span_range_iff_exists_fun ℂ (v := v ∘ t)).mp
    rw [independent.span_eq_top_of_card_eq_finrank' eq]
    trivial
  obtain ⟨c,hc⟩ := expand (v p)
  obtain ⟨i,hi⟩ : ∃ i, c i ≠ 0 := by
    by_contra! z
    exact nz (by rw [← hc]; simp [z])
  obtain ⟨j,hj⟩ := inner i
  let D := F (t i) (t j)
  have a : Commute (A i) D := laws.touch _ _ _
  have b : Commute (A j) D := by
    unfold D
    rw [laws.symm]
    exact laws.touch _ _ _
  have only (k : κ) (u : k ≠ j) : k = i ∨ D (v (t k)) = 0 :=
    or_iff_not_imp_left.mpr fun w => support _ _ _ (inj.ne w) (inj.ne u)
  have ai : A i (D (v (t i))) = 0 := by
    have e : A i (D (v p)) = 0 := by
      rw [show D (v p) = 0 from support _ _ _ (fun e => out ⟨i,e.symm⟩)
        (fun e => out ⟨j,e.symm⟩),map_zero]
    rw [← End.mul_apply,a.eq,End.mul_apply,← hc,coord,map_smul] at e
    rw [← End.mul_apply,a.eq,End.mul_apply]
    exact (smul_eq_zero.mp e).resolve_left hi
  have ne : i ≠ j := by
    rintro rfl
    rw [laws.diag] at hj
    exact hj rfl
  have aj : A j (D (v (t i))) = 0 := by
    rw [← End.mul_apply,b.eq,End.mul_apply,show A j (v (t i)) = 0 from
      support _ _ _ (inj.ne ne) (fun e => off j ⟨i,e⟩),map_zero]
  obtain ⟨d,hd⟩ := expand (D (v (t i)))
  rw [← hd,coord] at ai aj
  apply hj
  apply laws.square
  change D (D (v (t i))) = 0
  rw [← hd,map_sum]
  apply Finset.sum_eq_zero
  intro k _
  rw [map_smul]
  by_cases u : k = j
  · rw [u,(smul_eq_zero.mp aj).resolve_right (hit _),zero_smul]
  rcases only k u with rfl|h
  · rw [(smul_eq_zero.mp ai).resolve_right (hit _),zero_smul]
  rw [h,smul_zero]

end CatLib.Frobenius.Boundary
