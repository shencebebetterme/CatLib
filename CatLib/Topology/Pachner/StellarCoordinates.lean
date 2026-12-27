/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-27 13:38:34 +08:00
-/
module

public import CatLib.Topology.SimplicialComplex.BistellarPL
public import CatLib.Topology.SimplicialComplex.OnFinsupp
public import CatLib.Topology.SimplicialComplex.Pachner.Faces

/-! # Realising a stellar subdivision by a linear map

Send the new vertex to the barycentre of the face `A`. At least one old
vertex of `A` is missing from every new simplex. Hence the coordinate of
the new vertex is recovered by taking the smallest coordinate on `A`
and multiplying by its cardinality.
-/

@[expose] public section
noncomputable section
namespace PreAbstractSimplicialComplex
open Finset Geometry.SimplicialComplex

variable {V : Type*} [DecidableEq V] {K : PreAbstractSimplicialComplex V} {A : Finset V}
local notation "star" K:max A:max =>
  (PreAbstractSimplicialComplex.stellarSubdivision (PreAbstractSimplicialComplex.map K some)
    (Finset.image some A) none)

/-- Barycentric coordinates in the subdivision, including the new vertex `none`. -/
theorem mem_stellarSubdivision_iff (x : Option V →₀ ℝ) :
    x ∈ (star K A).realization.space ↔
      ∃ s ∈ K.faces, (∀ i, 0 ≤ x i) ∧ x none + ∑ i ∈ s, x (some i) = 1 ∧
        (∀ i, i ∉ s → x (some i) = 0) ∧ (A ⊆ s ∨ x none = 0) ∧
        ∃ i ∈ A, x (some i) = 0 := by
  rw [realization, mem_space_onFinsupp]
  have himg : ∀ u : Finset V, A.image some ⊆ u.image some ↔ A ⊆ u := fun _ =>
    image_subset_image_iff (Option.some_injective V)
  constructor
  · rintro ⟨t, (⟨⟨u, hu, rfl⟩, ha⟩ | ⟨w, ⟨hw, ha⟩, rfl⟩), hpos, hsum, hx⟩
    · have h0 := hx none (by simp)
      obtain ⟨i, hi, hiu⟩ := not_subset.mp (mt (himg u).mpr ha)
      rw [sum_image (Option.some_injective V).injOn] at hsum
      exact ⟨u, hu, hpos, by rwa [h0, zero_add], fun j hj => hx _ (by simp [hj]),
        Or.inr h0, i, hi, hx _ (by simp [hiu])⟩
    · obtain ⟨s, hs, eq⟩ := hw
      obtain ⟨u, hus, rfl⟩ : ∃ u ⊆ s, u.image some = w :=
        subset_image_iff.mp (subset_union_right.trans eq.symm.subset)
      obtain ⟨i, hi, hiu⟩ := not_subset.mp (mt (himg u).mpr ha)
      rw [sum_insert (by simp), sum_image (Option.some_injective V).injOn] at hsum
      have off (j) (hj : j ∉ u) : x (some j) = 0 := hx _ (by simp [hj])
      exact ⟨s, hs, hpos, by rwa [← sum_subset hus (fun j _ hj => off j hj)],
        fun j hj => off j (mt (@hus j) hj), Or.inl ((himg s).mp (subset_union_left.trans eq.symm.subset)),
        i, hi, off i hiu⟩
  · rintro ⟨s, hs, hpos, hsum, hx, h, i, hi, h0⟩
    by_cases has : A ⊆ s
    · have eq : A ∪ s.erase i = s := by
        rw [union_erase_of_mem hi, union_eq_right.mpr has]
      refine ⟨insert none ((s.erase i).image some), Or.inr ⟨_, ⟨?_, ?_⟩, rfl⟩, hpos, ?_, ?_⟩
      · exact ⟨s, hs, by rw [← image_union, eq]⟩
      · exact mt (himg _).mp fun h => notMem_erase _ _ (h hi)
      · rw [sum_insert (by simp), sum_image (Option.some_injective V).injOn]
        rwa [← sum_erase_add s (fun j => x (some j)) (has hi), h0, add_zero] at hsum
      · rintro (_ | j) hj
        · simp at hj
        · by_cases hji : j = i
          · exact hji ▸ h0
          · exact hx j (by simpa [hji] using hj)
    · have hn := h.resolve_left has
      refine ⟨s.image some, Or.inl ⟨⟨s, hs, rfl⟩, mt (himg s).mp has⟩, hpos, ?_, ?_⟩
      · rw [sum_image (Option.some_injective V).injOn]
        rwa [hn, zero_add] at hsum
      · rintro (_ | j) hj
        · exact hn
        · exact hx j (by simpa using hj)

/-- The linear map that distributes the new coordinate equally over the vertices of A. -/
def barycentreMap (A : Finset V) : (Option V →₀ ℝ) →ₗ[ℝ] (V →₀ ℝ) :=
  Finsupp.lcomapDomain some (Option.some_injective V) +
    (Finsupp.lapply none).smulRight (Finsupp.indicator A (fun _ _ => (A.card : ℝ)⁻¹))

theorem barycentreMap_apply (x : Option V →₀ ℝ) (i : V) :
    barycentreMap A x i = x (some i) + if i ∈ A then x none / A.card else 0 := by
  by_cases hi : i ∈ A <;> simp [barycentreMap, hi, div_eq_mul_inv, Finsupp.lcomapDomain_apply]

theorem sum_barycentreMap (x : Option V →₀ ℝ) (hA : A.Nonempty) {s : Finset V}
    (hs : A ⊆ s ∨ x none = 0) :
    ∑ i ∈ s, barycentreMap A x i = x none + ∑ i ∈ s, x (some i) := by
  simp only [barycentreMap_apply, sum_add_distrib]
  rcases hs with ha | h
  · rw [sum_ite_mem, inter_eq_right.mpr ha, sum_const, nsmul_eq_mul, add_comm,
      mul_div_cancel₀ _ (Nat.cast_ne_zero.mpr hA.card_pos.ne')]
  · simp [h]

theorem bijOn_barycentreMap (hA : A.Nonempty) :
    Set.BijOn (barycentreMap A) (star K A).realization.space K.realization.space := by
  have hp : 0 < (A.card : ℝ) := Nat.cast_pos.mpr hA.card_pos
  have le {x y : Option V →₀ ℝ} (hx : x ∈ (star K A).realization.space)
      (hy : y ∈ (star K A).realization.space) (he : barycentreMap A x = barycentreMap A y) :
      x none ≤ y none := by
    obtain ⟨_, _, hpos, -⟩ := (mem_stellarSubdivision_iff x).mp hx
    obtain ⟨_, _, _, _, _, _, i, hi, h0⟩ := (mem_stellarSubdivision_iff y).mp hy
    have hi' := DFunLike.congr_fun he i
    rw [barycentreMap_apply, barycentreMap_apply, ite_eq_left hi, ite_eq_left hi, h0, zero_add] at hi'
    exact (div_le_div_iff_of_pos_right hp).mp (hi' ▸ le_add_of_nonneg_left (hpos (some i)))
  refine ⟨?_, ?_, ?_⟩
  · intro x hx
    obtain ⟨s, hs, hpos, hsum, hoff, ha, -⟩ := (mem_stellarSubdivision_iff x).mp hx
    refine (mem_space_onFinsupp _ _).mpr ⟨s, hs, ?_, (sum_barycentreMap x hA ha).trans hsum, ?_⟩
    · intro i
      rw [barycentreMap_apply]
      exact add_nonneg (hpos _) (by split; exacts [div_nonneg (hpos _) hp.le, le_rfl])
    · intro i hi
      rcases ha with h | h
      · simp [barycentreMap_apply, hoff i hi, mt (@h i) hi]
      · simp [barycentreMap_apply, hoff i hi, h]
  · intro x hx y hy he
    have h := le_antisymm (le hx hy he) (le hy hx he.symm)
    ext (_ | i)
    · exact h
    · have eq := DFunLike.congr_fun he i
      rw [barycentreMap_apply, barycentreMap_apply, h] at eq
      exact add_right_cancel eq
  · intro y hy
    obtain ⟨s, hs, hpos, hsum, hoff⟩ := (mem_space_onFinsupp _ _).mp hy
    obtain ⟨j, hj, hmin⟩ := exists_min_image A y hA
    let f : Option V → ℝ := fun o =>
      o.elim (y j * A.card) fun i => y i - if i ∈ A then y j else 0
    have off (i) (hi : i ∉ s) : f (some i) = 0 := by
      by_cases hiA : i ∈ A
      · have h := le_antisymm ((hmin i hiA).trans_eq (hoff i hi)) (hpos j)
        simp [f, h, hoff i hi]
      · simp [f, hiA, hoff i hi]
    let x := Finsupp.onFinset (insert none (s.image some)) f (by
      rintro (_ | i) hi
      · simp
      · exact mem_insert_of_mem (mem_image_of_mem some (by by_contra h; exact hi (off i h))))
    have eq : barycentreMap A x = y := by
      ext i
      rw [barycentreMap_apply]
      change y i - _ + (if i ∈ A then y j * (A.card : ℝ) / A.card else 0) = y i
      rw [mul_div_cancel_right₀ _ hp.ne', sub_add_cancel]
    have ha : A ⊆ s ∨ x none = 0 := by
      by_cases h : A ⊆ s
      · exact Or.inl h
      obtain ⟨i, hiA, hi⟩ := not_subset.mp h
      have h := le_antisymm ((hmin i hiA).trans_eq (hoff i hi)) (hpos j)
      exact Or.inr (show y j * A.card = 0 by rw [h, zero_mul])
    refine ⟨x, (mem_stellarSubdivision_iff x).mpr ⟨s, hs, ?_, ?_, off, ha, j, hj, ?_⟩, eq⟩
    · rintro (_ | i)
      · exact mul_nonneg (hpos j) hp.le
      · change 0 ≤ y i - (if i ∈ A then y j else 0)
        exact sub_nonneg.mpr (by split; exacts [hmin i ‹_›, hpos i])
    · rw [← sum_barycentreMap x hA ha, eq, hsum]
    · change y j - (if j ∈ A then y j else 0) = 0
      rw [ite_eq_left hj, sub_self]

end PreAbstractSimplicialComplex
