/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-27 17:49:04 +08:00
-/
module

public import CatLib.FusionCategory.Frobenius.SmallGraph

/-! # Uniqueness of edge weights below spectral radius two

If two systems with the same row sums differ, choose a vertex of
smallest Perron weight among the endpoints of disagreeing edges. At
least two such edges must meet there, contradicting the strict radius
bound.
-/

@[expose] public section
namespace CatLib.Frobenius.SmallGraph
open Finset
open scoped Classical
variable {I : Type*} [Fintype I] (m : I → I → ℕ) (sym : ∀ i j, m i j = m j i)
    {r : ℝ} (d : I → ℝ) (pos : ∀ i, 0 < d i)
    (fp : ∀ i, ∑ j, (m i j : ℝ) * d j = r * d i)
    {k : Type*} [Field k] (a b : I → I → kˣ)
    (same : ∀ i, ∑ j ∈ univ.filter (fun j => m i j ≠ 0), (a i j : k) / a j i =
      ∑ j ∈ univ.filter (fun j => m i j ≠ 0), (b i j : k) / b j i)

include sym pos fp same in
theorem edge_ratios (small : r < 2) (i j : I) (edge : m i j ≠ 0) :
    (a i j : k) / a j i = (b i j : k) / b j i := by
  let diff (x y : I) := (a x y : k) / a y x - (b x y : k) / b y x
  let S := univ.filter (fun x => ∃ y, m x y ≠ 0 ∧ diff x y ≠ 0)
  by_contra bad
  obtain ⟨x,hx,min⟩ := exists_min_image S d
    ⟨i,mem_filter.mpr ⟨mem_univ _,j,edge,sub_ne_zero.mpr bad⟩⟩
  obtain ⟨y,e,ne⟩ := (mem_filter.mp hx).2
  have ge (z : I) (ez : m x z ≠ 0) (nz : diff x z ≠ 0) : d x ≤ (m x z : ℝ) * d z := by
    have rev : diff z x ≠ 0 := by
      intro h
      apply nz
      exact sub_eq_zero.mpr (by simpa only [inv_div] using congrArg Inv.inv (sub_eq_zero.mp h))
    apply le_trans (min z (mem_filter.mpr ⟨mem_univ _,x,by rwa [sym],rev⟩))
    exact le_mul_of_one_le_left (pos z).le (by exact_mod_cast Nat.one_le_iff_ne_zero.mpr ez)
  apply ne
  have row : ∑ z ∈ univ.filter (fun z => m x z ≠ 0), diff x z = 0 := by
    unfold diff
    rw [sum_sub_distrib,same,sub_self]
  rw [sum_eq_single_of_mem y (mem_filter.mpr ⟨mem_univ _,e⟩)] at row
  · exact row
  intro z hz zy
  by_contra nz
  have bound := sum_le_sum_of_subset_of_nonneg (subset_univ ({z,y} : Finset I))
    (f:=fun t => (m x t : ℝ) * d t) (fun t _ _ => mul_nonneg (Nat.cast_nonneg _) (pos t).le)
  rw [sum_pair zy,fp] at bound
  linarith [ge z (mem_filter.mp hz).2 nz,ge y e ne,mul_lt_mul_of_pos_right small (pos x)]

end CatLib.Frobenius.SmallGraph
