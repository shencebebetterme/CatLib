/-
Copyright 2026 Anthropic PBC. Apache-2.0.
Adapted for CatLib from quantum-topology 4934c65, Lean 4.35.
-/
module

public import CatLib.AlgebraicTopology.Realization.Maps
public import Mathlib.Topology.CompactOpen
public import CatLib.Topology.Simplex.Cube

@[expose] public section

open Convexity
open scoped Convexity.StdSimplex

/-!
# Homotopy extension for subcomplexes

* `SSet.exists_simplex_retraction`: the cylinder on a simplex retracts onto its base and its
  boundary, using the relative cube lifting construction.
* `SSet.exists_homotopy_extend`: a homotopy on the realisation of a subcomplex extends over the
  realisation of the whole simplicial set, from any map that extends its starting map.
-/

noncomputable section

universe u v

open CategoryTheory Simplicial Opposite Limits

namespace SSet

variable {X : SSet.{u}}

/-- The cylinder on a simplex retracts onto the union of its base and the cylinder on the
boundary. -/
theorem exists_simplex_retraction (n : ℕ) :
    ∃ r : C(unitInterval × StdSimplex ℝ (Fin (n + 1)),
        unitInterval × StdSimplex ℝ (Fin (n + 1))),
      (∀ p, (r p).1 = 0 ∨ ∃ j, (r p).2 j = 0) ∧
        ∀ p, (p.1 = 0 ∨ ∃ j, p.2 j = 0) → r p = p := by
  let e := StdSimplex.cubeHomeomorph n
  let f := (Homeomorph.prodComm unitInterval _).trans
    (e.symm.prodCongr (Homeomorph.refl unitInterval))
  have mem (p : unitInterval × StdSimplex ℝ (Fin (n + 1))) :
      f p ∈ Cube.Relative.openBox n ↔ p.1 = 0 ∨ ∃ j, p.2 j = 0 := by
    change (p.1 = 0 ∨ e.symm p.2 ∈ Cube.boundary _) ↔ _
    rw [← StdSimplex.exists_cubeHomeomorph_eq_zero_iff]
    simp only [e, Homeomorph.apply_symm_apply]
  refine ⟨⟨fun p => f.symm (Cube.Relative.boxProj n (f p)), by fun_prop⟩,
    fun p => (mem _).1 ?_, fun p hp => ?_⟩
  · change f (f.symm (Cube.Relative.boxProj n (f p))) ∈ _
    rw [Homeomorph.apply_symm_apply]
    exact Cube.Relative.boxProj_mem _
  · change f.symm (Cube.Relative.boxProj n (f p)) = _
    rw [Cube.Relative.boxProj_of_mem ((mem p).2 hp), Homeomorph.symm_apply_apply]

/-- A homotopy on the realisation of a subcomplex extends over the whole realisation, from any
map that extends the starting map. -/
theorem exists_homotopy_extend {Z : Type v} [TopologicalSpace Z] (A : X.Subcomplex)
    (f : C(SSet.toTop.obj X, Z))
    (H : C(unitInterval × SSet.toTop.obj (A : SSet.{u}), Z))
    (h0 : ∀ a, H (0, a) = f (SSet.toTop.map A.ι a)) :
    ∃ G : C(unitInterval × SSet.toTop.obj X, Z), (∀ x, G (0, x) = f x) ∧
      ∀ p : unitInterval × SSet.toTop.obj (A : SSet.{u}),
        G (p.1, SSet.toTop.map A.ι p.2) = H p := by
  classical
  have hι := isClosedEmbedding_toTop_map A.ι
  let e := hι.isEmbedding.toHomeomorph
  let flip : C(SSet.toTop.obj (A : SSet.{u}), C(unitInterval, Z)) :=
    ContinuousMap.curry (H.comp ⟨fun p => (p.2, p.1), continuous_snd.prodMk continuous_fst⟩)
  let g : C(Set.range (SSet.toTop.map A.ι), C(unitInterval, Z)) :=
    flip.comp ⟨e.symm, e.symm.continuous⟩
  have hg : ∀ a : Set.range (SSet.toTop.map A.ι), g a 0 = f a.1 := fun a => by
    obtain ⟨x, rfl⟩ := e.surjective a
    change H (0, e.symm (e x)) = f (SSet.toTop.map A.ι x)
    rw [e.symm_apply_apply, h0]
  suffices hcells : ∀ n (σ : X.nonDegenerate n)
      (b : {t : StdSimplex ℝ (Fin (n + 1)) // ∃ j, t j = 0} → C(unitInterval, Z)),
      Continuous b → (∀ t, b t 0 = f (simplexMap σ.1 t.1)) →
      ∃ c : C(StdSimplex ℝ (Fin (n + 1)), C(unitInterval, Z)),
        (∀ t, c t.1 = b t) ∧ ∀ t, c t 0 = f (simplexMap σ.1 t) by
    obtain ⟨G, hGS, hG0⟩ := exists_extend_cells (Set.range (SSet.toTop.map A.ι))
      hι.isClosed_range
      (fun n σ t s ht hs h => (simplexMap_mem_range_toTop_map_iff A σ s hs).2
        ((simplexMap_mem_range_toTop_map_iff A σ t ht).1 h))
      g (fun x v => v 0 = f x) hg fun n σ _ => hcells n σ
    refine ⟨⟨fun p => G p.2 p.1, (ContinuousMap.continuous_uncurry_of_continuous G).comp
      (continuous_snd.prodMk continuous_fst)⟩, hG0, fun p => ?_⟩
    change G (SSet.toTop.map A.ι p.2) p.1 = H p
    refine (DFunLike.congr_fun (hGS (e p.2)) p.1).trans ?_
    change H (p.1, e.symm (e p.2)) = H p
    rw [e.symm_apply_apply]
  intro n σ b hb hb0
  obtain ⟨r, hr, hr'⟩ := exists_simplex_retraction n
  let B : Set (StdSimplex ℝ (Fin (n + 1))) := {t | ∃ j, t j = 0}
  let F : unitInterval × StdSimplex ℝ (Fin (n + 1)) → Z := fun p =>
    if hp : p.2 ∈ B then b ⟨p.2, hp⟩ p.1 else f (simplexMap σ.1 p.2)
  let S₀ : Set (unitInterval × StdSimplex ℝ (Fin (n + 1))) := {p | p.1 = 0}
  let S₁ : Set (unitInterval × StdSimplex ℝ (Fin (n + 1))) := {p | p.2 ∈ B}
  have hF₀ : ContinuousOn F S₀ := by
    refine ((f.continuous.comp ((simplexMap σ.1).continuous.comp
      continuous_snd)).continuousOn).congr fun p hp => ?_
    by_cases hB : p.2 ∈ B
    · rw [show F p = b ⟨p.2, hB⟩ p.1 from dite_eq_left hB, show p.1 = 0 from hp]
      exact hb0 ⟨p.2, hB⟩
    · exact dite_eq_right hB
  have hF₁ : ContinuousOn F S₁ := by
    rw [continuousOn_iff_continuous_domRestrict]
    have hc : Continuous fun p : S₁ => b ⟨p.1.2, p.2⟩ p.1.1 :=
      (ContinuousMap.continuous_uncurry_of_continuous ⟨b, hb⟩).comp
        (((continuous_snd.comp continuous_subtype_val).subtype_mk _).prodMk
          (continuous_fst.comp continuous_subtype_val))
    exact hc.congr fun p => (dite_eq_left p.2 : F p.1 = b ⟨p.1.2, p.2⟩ p.1.1).symm
  have hF : ContinuousOn F (S₀ ∪ S₁) := hF₀.union_of_isClosed hF₁
    (isClosed_eq continuous_fst continuous_const)
    ((isClosed_exists_eq_zero n).preimage continuous_snd)
  have hcF : Continuous fun p => F (r p) :=
    hF.comp_continuous r.continuous fun p => (hr p).imp id id
  refine ⟨ContinuousMap.curry ⟨fun p => F (r (p.2, p.1)),
    hcF.comp (continuous_snd.prodMk continuous_fst)⟩, fun t => ContinuousMap.ext fun s => ?_,
    fun t => ?_⟩
  · change F (r (s, t.1)) = b t s
    rw [hr' _ (Or.inr t.2)]
    exact dite_eq_left (show t.1 ∈ B from t.2)
  · change F (r (0, t)) = f (simplexMap σ.1 t)
    rw [hr' _ (Or.inl rfl)]
    by_cases hB : t ∈ B
    · exact (dite_eq_left hB).trans (hb0 ⟨t, hB⟩)
    · exact dite_eq_right hB

end SSet
