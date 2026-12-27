/-
Copyright 2026 Anthropic PBC. Apache-2.0.
Adapted for CatLib from quantum-topology 4934c65, Lemmas/Topology/SimplexPieces.
-/
module

public import Mathlib.Geometry.Convex.ConvexSpace.PathConnectedSpaceStdSimplex
public import Mathlib.Geometry.Convex.ConvexSpace.Barycenter
public import Mathlib.Geometry.Convex.ConvexSpace.CompactSpaceStdSimplex
public import CatLib.Topology.SimplexBall
public import Mathlib.Topology.Homeomorph.Lemmas
public import Mathlib.Geometry.Manifold.Instances.Sphere
public import Mathlib.Analysis.Convex.Contractible
public import Mathlib.Analysis.Normed.Module.Ball.RadialEquiv
public import Mathlib.Analysis.Normed.Module.Connected

@[expose] public section

open Convexity

/-!
# Homotopy types of simplex horns and punctured boundaries

The barycentric embedding realizes a horn as a star-convex set.
The ball chart gives the sphere and punctured-ball description of the boundary.
The stereographic projection argument is adapted from Lemmas/SingularHomology/SphereTopology.
-/
open Set Metric
namespace Metric
open Module
section Stereographic

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Stereographic projection from `v` identifies the unit sphere with `v` removed with the
hyperplane orthogonal to `v`. -/
noncomputable def sphereComplSingletonHomeomorph (v : sphere (0 : E) 1) :
    ↥({v}ᶜ : Set (sphere (0 : E) 1)) ≃ₜ (ℝ ∙ (v : E))ᗮ :=
  (stereographic (norm_eq_of_mem_sphere v)).toHomeomorphSourceTarget.trans
    (Homeomorph.Set.univ _)

theorem sphereComplSingletonHomeomorph_neg (v : sphere (0 : E) 1)
    (h : -v ∈ ({v}ᶜ : Set (sphere (0 : E) 1))) :
    sphereComplSingletonHomeomorph v ⟨-v, h⟩ = 0 :=
  stereographic_apply_neg v

/-- The unit sphere of a real inner product space with one point removed is contractible. -/
theorem contractibleSpace_sphere_compl_singleton (v : sphere (0 : E) 1) :
    ContractibleSpace ↥({v}ᶜ : Set (sphere (0 : E) 1)) :=
  (sphereComplSingletonHomeomorph v).contractibleSpace

end Stereographic
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- In a real normed space the inclusion of the unit sphere in the closed unit ball with the
origin removed is a homotopy equivalence: the radial projection `y ↦ ‖y‖⁻¹ • y` is an inverse,
and the segments from `‖y‖⁻¹ • y` to `y` stay in the punctured ball. -/
theorem exists_homotopyEquiv_sphere_closedBall_diff_zero :
    ∃ e : ContinuousMap.HomotopyEquiv (sphere (0 : E) 1) ↥(closedBall (0 : E) 1 \ {0}),
      ∀ x, (e x : E) = x := by
  have hn : ∀ y : ↥(closedBall (0 : E) 1 \ {0}), ‖(y : E)‖ ≠ 0 := fun y =>
    norm_ne_zero_iff.2 y.2.2
  have hle : ∀ y : ↥(closedBall (0 : E) 1 \ {0}), ‖(y : E)‖ ≤ 1 := fun y => by
    simpa using y.2.1
  let i : C(sphere (0 : E) 1, ↥(closedBall (0 : E) 1 \ {0})) :=
    ⟨fun x => ⟨x.1, sphere_subset_closedBall x.2, ne_zero_of_mem_unit_sphere x⟩, by fun_prop⟩
  have hrm : ∀ y : ↥(closedBall (0 : E) 1 \ {0}), ‖(y : E)‖⁻¹ • (y : E) ∈ sphere (0 : E) 1 :=
    fun y => by
      rw [mem_sphere_zero_iff_norm, norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ (hn y)]
  have hrc : Continuous fun y : ↥(closedBall (0 : E) 1 \ {0}) => ‖(y : E)‖⁻¹ • (y : E) :=
    ((continuous_norm.comp continuous_subtype_val).inv₀ hn).smul continuous_subtype_val
  let r : C(↥(closedBall (0 : E) 1 \ {0}), sphere (0 : E) 1) :=
    ⟨fun y => ⟨‖(y : E)‖⁻¹ • (y : E), hrm y⟩, hrc.subtype_mk hrm⟩
  have hri : r.comp i = ContinuousMap.id _ := by
    ext x
    simp [i, r]
  have hHm : ∀ p : unitInterval × ↥(closedBall (0 : E) 1 \ {0}),
      ((p.1 : ℝ) + (1 - (p.1 : ℝ)) / ‖(p.2 : E)‖) • (p.2 : E) ∈ closedBall (0 : E) 1 \ {0} := by
    intro p
    have h0 := p.1.2.1
    have h1 := p.1.2.2
    have hy0 : 0 < ‖(p.2 : E)‖ := lt_of_le_of_ne (norm_nonneg _) (hn p.2).symm
    have hc : 0 < (p.1 : ℝ) + (1 - (p.1 : ℝ)) / ‖(p.2 : E)‖ := by
      rcases eq_or_lt_of_le h1 with h | h
      · rw [h]
        simp
      · have : 0 < (1 - (p.1 : ℝ)) / ‖(p.2 : E)‖ := div_pos (by linarith) hy0
        linarith
    refine ⟨?_, ?_⟩
    · rw [mem_closedBall_zero_iff, norm_smul, Real.norm_of_nonneg hc.le, add_mul,
        div_mul_cancel₀ _ (hn p.2)]
      nlinarith [hle p.2]
    · rw [mem_singleton_iff, smul_eq_zero, not_or]
      exact ⟨hc.ne', p.2.2.2⟩
  have hHc : Continuous fun p : unitInterval × ↥(closedBall (0 : E) 1 \ {0}) =>
      ((p.1 : ℝ) + (1 - (p.1 : ℝ)) / ‖(p.2 : E)‖) • (p.2 : E) :=
    ((continuous_subtype_val.comp continuous_fst).add
      ((continuous_const.sub (continuous_subtype_val.comp continuous_fst)).div
        (continuous_norm.comp (continuous_subtype_val.comp continuous_snd))
        fun p => hn p.2)).smul (continuous_subtype_val.comp continuous_snd)
  let H : C(unitInterval × ↥(closedBall (0 : E) 1 \ {0}), ↥(closedBall (0 : E) 1 \ {0})) :=
    ⟨fun p => ⟨_, hHm p⟩, hHc.subtype_mk hHm⟩
  refine ⟨⟨i, r, ?_, ⟨⟨H, fun y => ?_, fun y => ?_⟩⟩⟩, fun x => rfl⟩
  · rw [hri]
  · apply Subtype.ext
    simp [H, i, r]
  · apply Subtype.ext
    simp [H]

end Metric

namespace Convexity.StdSimplex

theorem contractibleSpace (n : ℕ) : ContractibleSpace (StdSimplex ℝ (Fin (n + 1))) := by
  obtain ⟨φ,hc,hi,hr,-⟩ := SimplexBall.exists_map_closedBall n
  have he := (hc.isClosedEmbedding hi).isEmbedding
  have := (convex_closedBall (0 : EuclideanSpace ℝ (Fin n)) 1).contractibleSpace
    (nonempty_closedBall.mpr zero_le_one)
  exact (he.toHomeomorph.trans (Homeomorph.setCongr hr)).contractibleSpace

/-- The horn consisting of faces through the first vertex contracts to it. -/
theorem contractibleSpace_horn (m : ℕ) :
    ContractibleSpace ↥{x : StdSimplex ℝ (Fin (m + 2)) | ∃ i, i ≠ 0 ∧ x.weights i = 0} := by
  let V := Fin (m + 2)
  let S := {x : StdSimplex ℝ V | ∃ i, i ≠ 0 ∧ x.weights i = 0}
  let e : StdSimplex ℝ V → V → ℝ := fun x => x.weights
  have hstar : StarConvex ℝ (e (.single 0)) (e '' S) := by
    rintro _ ⟨x, ⟨i, hi, hx⟩, rfl⟩ a b ha hb hab
    refine ⟨convexCombPair a b ha hb hab (.single 0) x, ⟨i, hi, ?_⟩, ?_⟩
    · simp [hi.symm, hx]
    · ext j
      simp [e, Finsupp.single_apply]
  have hne : S.Nonempty := ⟨.single 0, 1, by simp [V], by simp⟩
  have := hstar.contractibleSpace (hne.image e)
  exact ((isEmbedding_toFun_comp_weights ℝ V).homeomorphImage S).contractibleSpace

/-- The boundary of the standard simplex with one point removed is contractible: the boundary
is a sphere, and a sphere with one point removed is contractible. -/
theorem contractibleSpace_boundary_diff_singleton (m : ℕ) (c : StdSimplex ℝ (Fin (m + 2)))
    (hc : ∃ i, c.weights i = 0) :
    ContractibleSpace ↥({x : StdSimplex ℝ (Fin (m + 2)) | ∃ i, x.weights i = 0} \ {c}) := by
  obtain ⟨φ, hφc, hφi, hφr, hφb⟩ := SimplexBall.exists_map_closedBall (m + 1)
  have : CompactSpace (StdSimplex ℝ (Fin (m + 2))) :=
    inferInstance
  have hφ : Topology.IsEmbedding φ := (hφc.isClosedEmbedding hφi).isEmbedding
  let v : sphere (0 : EuclideanSpace ℝ (Fin (m + 1))) 1 :=
    ⟨φ c, mem_sphere_zero_iff_norm.2 ((hφb c).2 hc)⟩
  have himg : φ '' ({x : StdSimplex ℝ (Fin (m + 2)) | ∃ i, x.weights i = 0} \ {c}) =
      Subtype.val '' ({v}ᶜ : Set (sphere (0 : EuclideanSpace ℝ (Fin (m + 1))) 1)) := by
    ext y
    constructor
    · rintro ⟨x, ⟨hx, hxc⟩, rfl⟩
      refine ⟨⟨φ x, mem_sphere_zero_iff_norm.2 ((hφb x).2 hx)⟩, fun h => hxc ?_, rfl⟩
      exact hφi (congrArg Subtype.val (mem_singleton_iff.1 h))
    · rintro ⟨w, hw, rfl⟩
      have hw' : (w : EuclideanSpace ℝ (Fin (m + 1))) ∈ range φ := by
        rw [hφr]
        exact sphere_subset_closedBall w.2
      obtain ⟨x, hx⟩ := hw'
      refine ⟨x, ⟨(hφb x).1 ?_, fun h => hw ?_⟩, hx⟩
      · rw [hx]
        exact mem_sphere_zero_iff_norm.1 w.2
      · apply Subtype.ext
        rw [← hx, mem_singleton_iff.1 h]
  have := contractibleSpace_sphere_compl_singleton v
  exact ((hφ.homeomorphImage _).trans ((Homeomorph.setCongr himg).trans
    (Topology.IsEmbedding.subtypeVal.homeomorphImage _).symm)).contractibleSpace

/-- For some interior point `b` of the standard simplex, the inclusion of the boundary of the
simplex in the simplex with `b` removed is a homotopy equivalence: under a homeomorphism of the
simplex with the closed unit ball that sends `b` to the centre, it is the inclusion of the unit
sphere in the punctured ball. -/
theorem exists_homotopyEquiv_boundary_compl_singleton (m : ℕ) :
    ∃ b : StdSimplex ℝ (Fin (m + 1)), (∀ i, b.weights i ≠ 0) ∧
      ∃ e : ContinuousMap.HomotopyEquiv ↥{x : StdSimplex ℝ (Fin (m + 1)) | ∃ i, x.weights i = 0}
          ↥({b}ᶜ : Set (StdSimplex ℝ (Fin (m + 1)))),
        ∀ x, (e x : StdSimplex ℝ (Fin (m + 1))) = x.1 := by
  obtain ⟨φ, hφc, hφi, hφr, hφb⟩ := SimplexBall.exists_map_closedBall m
  have : CompactSpace (StdSimplex ℝ (Fin (m + 1))) :=
    inferInstance
  have hφ : Topology.IsEmbedding φ := (hφc.isClosedEmbedding hφi).isEmbedding
  have h0 : (0 : EuclideanSpace ℝ (Fin m)) ∈ range φ := by
    rw [hφr]
    simp
  obtain ⟨b, hb⟩ := h0
  have hbi : ∀ i, b.weights i ≠ 0 := fun i hi => by
    have := (hφb b).2 ⟨i, hi⟩
    rw [hb, norm_zero] at this
    exact zero_ne_one this
  have hA : φ '' {x : StdSimplex ℝ (Fin (m + 1)) | ∃ i, x.weights i = 0} =
      sphere (0 : EuclideanSpace ℝ (Fin m)) 1 := by
    ext y
    constructor
    · rintro ⟨x, hx, rfl⟩
      exact mem_sphere_zero_iff_norm.2 ((hφb x).2 hx)
    · intro hy
      have hy' : y ∈ range φ := by
        rw [hφr]
        exact sphere_subset_closedBall hy
      obtain ⟨x, rfl⟩ := hy'
      exact ⟨x, (hφb x).1 (mem_sphere_zero_iff_norm.1 hy), rfl⟩
  have hB : φ '' ({b}ᶜ : Set (StdSimplex ℝ (Fin (m + 1)))) =
      closedBall (0 : EuclideanSpace ℝ (Fin m)) 1 \ {0} := by
    ext y
    constructor
    · rintro ⟨x, hx, rfl⟩
      refine ⟨hφr ▸ mem_range_self x, fun h => hx ?_⟩
      exact hφi ((mem_singleton_iff.1 h).trans hb.symm)
    · rintro ⟨hy, hy0⟩
      rw [← hφr] at hy
      obtain ⟨x, rfl⟩ := hy
      refine ⟨x, fun h => hy0 ?_, rfl⟩
      rw [mem_singleton_iff.1 h, hb]
      exact mem_singleton _
  let eA := (hφ.homeomorphImage {x : StdSimplex ℝ (Fin (m + 1)) | ∃ i, x.weights i = 0}).trans
    (Homeomorph.setCongr hA)
  let eB := (hφ.homeomorphImage ({b}ᶜ : Set (StdSimplex ℝ (Fin (m + 1))))).trans
    (Homeomorph.setCongr hB)
  have heA : ∀ x, (eA x : EuclideanSpace ℝ (Fin m)) = φ x.1 := fun x => rfl
  have heB : ∀ x, (eB x : EuclideanSpace ℝ (Fin m)) = φ x.1 := fun x => rfl
  obtain ⟨e, he⟩ := exists_homotopyEquiv_sphere_closedBall_diff_zero
    (E := EuclideanSpace ℝ (Fin m))
  refine ⟨b, hbi, eA.toHomotopyEquiv.trans (e.trans eB.symm.toHomotopyEquiv), fun x => ?_⟩
  apply hφi
  have h1 : (eA.toHomotopyEquiv.trans (e.trans eB.symm.toHomotopyEquiv)) x =
      eB.symm (e (eA x)) := rfl
  rw [h1, ← heB, Homeomorph.apply_symm_apply, he, heA]

end Convexity.StdSimplex
