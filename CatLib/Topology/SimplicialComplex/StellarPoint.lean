/-
Copyright 2026 Anthropic PBC. Apache-2.0.
Selected declarations adapted for CatLib from quantum-topology 4934c65, Lean 4.35.
-/
module
/-
Stellar subdivisions of geometric simplicial complexes at points of their simplices.
-/
public import CatLib.Topology.SimplicialComplex.LinearBijOn

@[expose] public section
/-! # Stellar subdivision at a point -/

open Finset Finsupp

noncomputable section

namespace Geometry.SimplicialComplex

variable {E : Type*} [AddCommGroup E] [Module ℝ E]

/-- The barycentric weights supported on a member of the family `F`: nonnegative, of sum `1`. -/
def weights (F : Set (Finset E)) : Set (E →₀ ℝ) :=
  {c | c.support ∈ F ∧ (∀ v, 0 ≤ c v) ∧ linearCombination ℝ (fun _ => (1 : ℝ)) c = 1}

/-- A point lies in the convex hull of a finite set exactly when it is a combination with
nonnegative weights of sum `1` supported on the set. -/
theorem mem_convexHull_iff_exists_finsupp {s : Finset E} {x : E} :
    x ∈ convexHull ℝ (s : Set E) ↔ ∃ c : E →₀ ℝ, c.support ⊆ s ∧ (∀ v, 0 ≤ c v) ∧
      linearCombination ℝ (fun _ => (1 : ℝ)) c = 1 ∧ linearCombination ℝ id c = x := by
  rw [Finset.mem_convexHull']
  constructor
  · rintro ⟨w, hw, h1, hx⟩
    refine ⟨indicator s fun a _ => w a, support_indicator_subset _ _, fun v => ?_, ?_, ?_⟩
    · by_cases hv : v ∈ s
      · rw [indicator_of_mem hv]; exact hw v hv
      · rw [indicator_of_notMem hv]
    all_goals
      rw [linearCombination_apply,
        sum_of_support_subset _ (support_indicator_subset s fun a _ => w a) _ (by simp)]
    · exact (sum_congr rfl fun a ha => by
        rw [indicator_of_mem ha, smul_eq_mul, mul_one]).trans h1
    · exact (sum_congr rfl fun a ha => by rw [indicator_of_mem ha, id]).trans hx
  · rintro ⟨c, hc, h0, h1, hx⟩
    refine ⟨c, fun v _ => h0 v, ?_, ?_⟩
    · refine Eq.trans ?_ h1
      rw [linearCombination_apply, sum_of_support_subset c hc _ (by simp)]
      simp
    · rw [← hx, linearCombination_apply, sum_of_support_subset c hc _ (by simp)]
      rfl

omit [AddCommGroup E] [Module ℝ E] in
/-- Weights of sum `1` are not all zero. -/
theorem support_nonempty_of_weight_sum {c : E →₀ ℝ}
    (h : linearCombination ℝ (fun _ => (1 : ℝ)) c = 1) : c.support.Nonempty :=
  support_nonempty_iff.2 fun h0 => by simp [h0] at h

/-- The weights of a point of a face are weights on the complex. -/
theorem mem_weights_of_support_subset {K : SimplicialComplex ℝ E} {s : Finset E} (hs : s ∈ K.faces)
    {c : E →₀ ℝ} (hc : c.support ⊆ s) (h0 : ∀ v, 0 ≤ c v)
    (h1 : linearCombination ℝ (fun _ => (1 : ℝ)) c = 1) : c ∈ weights K.faces :=
  ⟨K.down_closed hs hc (support_nonempty_of_weight_sum h1), h0, h1⟩

/-- **Barycentric weights are unique** on a complex. -/
theorem injOn_weights (K : SimplicialComplex ℝ E) :
    Set.InjOn (linearCombination ℝ id) (weights K.faces) := by
  classical
  rintro c ⟨hc, hc0, hc1⟩ d ⟨hd, hd0, hd1⟩ h
  have hmem : linearCombination ℝ id c ∈
      convexHull ℝ ((c.support : Set E) ∩ (d.support : Set E)) :=
    K.inter_subset_convexHull hc hd
      ⟨mem_convexHull_iff_exists_finsupp.2 ⟨c, subset_rfl, hc0, hc1, rfl⟩,
        mem_convexHull_iff_exists_finsupp.2 ⟨d, subset_rfl, hd0, hd1, h.symm⟩⟩
  rw [← Finset.coe_inter] at hmem
  obtain ⟨e, he, he0, he1, hex⟩ := mem_convexHull_iff_exists_finsupp.1 hmem
  have aux : ∀ {c' : E →₀ ℝ}, c'.support ∈ K.faces →
      linearCombination ℝ (fun _ => (1 : ℝ)) c' = 1 → e.support ⊆ c'.support →
      linearCombination ℝ id c' = linearCombination ℝ id e → c' = e := by
    intro c' hc' h1' hsub hval
    ext v
    by_cases hv : v ∈ c'.support
    · have key := affineIndependent_iff.1 (K.indep hc') univ (fun a => (c' - e) (a : E)) ?_ ?_
        ⟨v, hv⟩ (mem_univ _)
      · exact sub_eq_zero.1 (by simpa using key)
      · have : linearCombination ℝ (fun _ => (1 : ℝ)) (c' - e) = 0 := by
          rw [map_sub, h1', he1, sub_self]
        rw [linearCombination_apply,
          sum_of_support_subset (c' - e)
            (support_sub.trans (union_subset subset_rfl hsub)) _ (by simp)] at this
        simpa [← Finset.sum_coe_sort c'.support] using this
      · have : linearCombination ℝ id (c' - e) = 0 := by rw [map_sub, hval, sub_self]
        rw [linearCombination_apply,
          sum_of_support_subset (c' - e)
            (support_sub.trans (union_subset subset_rfl hsub)) _ (by simp)] at this
        simpa [← Finset.sum_coe_sort c'.support] using this
    · rw [notMem_support_iff.1 hv, notMem_support_iff.1 fun h => hv (hsub h)]
  rw [aux hc hc1 (he.trans inter_subset_left) hex.symm,
    aux hd hd1 (he.trans inter_subset_right) (h.symm.trans hex.symm)]

/-- A linear map that carries the faces of an abstract complex, one-to-one on its vertices, onto
the faces of a geometric complex carries its standard realisation bijectively onto the
polyhedron. -/
theorem bijOn_linearCombination_space {κ : Type*} [DecidableEq κ] [DecidableEq E]
    (P : PreAbstractSimplicialComplex κ) (φ : κ → E) (K : SimplicialComplex ℝ E)
    (hinj : Set.InjOn φ {i | {i} ∈ P.faces})
    (hK : K.faces = (fun s => s.image φ) '' P.faces) :
    Set.BijOn (linearCombination ℝ φ) (onFinsupp (𝕜 := ℝ) P).space K.space := by
  classical
  have hX : ∀ s ∈ P.faces, Set.InjOn φ (s : Set κ) := fun s hs =>
    hinj.mono fun i hi =>
      (P.isRelLowerSet_faces hs).2 (singleton_subset_iff.2 hi) (singleton_nonempty i)
  have himg : ∀ s : Finset κ, linearCombination ℝ φ '' convexHull ℝ
      (↑(s.image fun i => Finsupp.single i (1 : ℝ)) : Set (κ →₀ ℝ)) =
        convexHull ℝ (↑(s.image φ) : Set E) := fun s => by
    rw [LinearMap.image_convexHull, ← Finset.coe_image, Finset.image_image]
    congr 2
    exact image_congr fun i _ => by simp
  have hspace : linearCombination ℝ φ '' (onFinsupp (𝕜 := ℝ) P).space = K.space := by
    ext y
    simp only [Set.mem_image, mem_space_iff]
    constructor
    · rintro ⟨x, ⟨t, ⟨s, hs, rfl⟩, hx⟩, rfl⟩
      exact ⟨_, hK.symm ▸ Set.mem_image_of_mem _ hs, himg s ▸ Set.mem_image_of_mem _ hx⟩
    · rintro ⟨t, ht, hy⟩
      rw [hK] at ht
      obtain ⟨s, hs, rfl⟩ := ht
      rw [← himg] at hy
      obtain ⟨x, hx, rfl⟩ := hy
      exact ⟨x, ⟨_, ⟨s, hs, rfl⟩, hx⟩, rfl⟩
  refine hspace ▸ Set.InjOn.bijOn_image ?_
  intro x hx y hy h
  have key : ∀ x ∈ (onFinsupp (𝕜 := ℝ) P).space, ∃ s ∈ P.faces, x.support ⊆ s ∧
      x.mapDomain φ ∈ weights K.faces ∧
        linearCombination ℝ id (x.mapDomain φ) = linearCombination ℝ φ x := by
    intro x hx
    obtain ⟨t, ⟨s, hs, rfl⟩, hxs⟩ := mem_space_iff.1 hx
    rw [Finset.coe_image] at hxs
    obtain ⟨w, hw0, hw1, hwx⟩ := by
      rw [← Finset.coe_image] at hxs
      exact Finset.mem_convexHull'.1 hxs
    rw [sum_image fun i _ j _ e => Finsupp.single_left_injective one_ne_zero e] at hw1 hwx
    simp only [Finsupp.smul_single, smul_eq_mul, mul_one] at hwx
    set g : κ → ℝ := fun i => w (Finsupp.single i 1) with hg
    have hxdef : x = ∑ i ∈ s, Finsupp.single i (g i) := hwx.symm
    have hmd : x.mapDomain φ = ∑ i ∈ s, Finsupp.single (φ i) (g i) := by
      rw [hxdef, mapDomain_finsetSum]
      simp
    refine ⟨s, hs, ?_, ?_, by simp [linearCombination_mapDomain]⟩
    · rw [hxdef]
      exact support_finsetSum.trans (biUnion_subset.2 fun i hi =>
        support_single_subset.trans (singleton_subset_iff.2 hi))
    · rw [hmd]
      refine mem_weights_of_support_subset (hK.symm ▸ Set.mem_image_of_mem _ hs)
        (support_finsetSum.trans (biUnion_subset.2 fun i hi =>
          support_single_subset.trans (singleton_subset_iff.2 (mem_image_of_mem φ hi))))
        (fun v => ?_) ?_
      · rw [finsetSum_apply]
        exact sum_nonneg fun i hi => by
          rw [single_apply]; split
          · exact hw0 _ (mem_image_of_mem _ hi)
          · rfl
      · simpa [hg] using hw1
  obtain ⟨s, hs, hxs, hxw, hxv⟩ := key x hx
  obtain ⟨t, ht, hyt, hyw, hyv⟩ := key y hy
  have hxy := K.injOn_weights hxw hyw (hxv.trans (h.trans hyv.symm))
  refine mapDomain_injOn {i | {i} ∈ P.faces} hinj ?_ ?_ hxy
  · exact fun i hi => (P.isRelLowerSet_faces hs).2 (singleton_subset_iff.2 (hxs hi))
      (singleton_nonempty i)
  · exact fun i hi => (P.isRelLowerSet_faces ht).2 (singleton_subset_iff.2 (hyt hi))
      (singleton_nonempty i)

end Geometry.SimplicialComplex
