/-
Copyright 2026 Anthropic PBC. Apache-2.0.
Adapted for CatLib from quantum-topology 4934c65, Lemmas/SingularHomology/SimplexChain.
-/
module

public import CatLib.AlgebraicTopology.SingularHomology.Chains
public import Mathlib.Geometry.Convex.ConvexSpace.PathConnectedSpaceStdSimplex
public import Mathlib.Geometry.Convex.ConvexSpace.Barycenter
public import Mathlib.Algebra.Category.ModuleCat.Abelian
public import Mathlib.Algebra.Category.ModuleCat.Colimits
public import Mathlib.AlgebraicTopology.SingularHomology.Basic
public import Mathlib.AlgebraicTopology.SimplicialSet.TopAdj

@[expose] public section

open Convexity

namespace CatLib.SimplexCoordinates
scoped instance {ι : Type} : CoeFun (StdSimplex ℝ ι) (fun _ => ι → ℝ) where
  coe t := t.weights
end CatLib.SimplexCoordinates
open scoped CatLib.SimplexCoordinates
/-
Singular chains given by single simplices, and their boundaries.
-/

/-!
# Chains carried by singular simplices

Mathlib's singular chain complex of a space `X` is built from the singular simplicial set of `X`
by a coproduct construction.  This file names the chain carried by one singular simplex, written
as a continuous map from the standard simplex, and proves the formulas that make explicit
computations possible: the boundary of such a chain is the alternating sum of its faces, and a
continuous map sends it to the chain of the composite simplex.

## Main definitions

* `AlgebraicTopology.simplexChain σ`: the integral singular chain of the singular simplex `σ`.
* `AlgebraicTopology.stdFace i`: the `i`-th face of the standard simplex, as a continuous map.

## Main results

* `AlgebraicTopology.d_simplexChain`: the boundary formula.
* `AlgebraicTopology.map_simplexChain`: functoriality.
* `AlgebraicTopology.range_stdFace`: the `i`-th face is the locus where the `i`-th coordinate
  vanishes.
* `AlgebraicTopology.not_injective_of_stdSimplex_real`: the triangle does not embed in the line.
-/

universe u

open CategoryTheory Opposite Simplicial

namespace AlgebraicTopology

variable {X : Type u} [TopologicalSpace X] {Y : Type u} [TopologicalSpace Y]

/-- The singular `n`-chain of `X` with integer coefficients carried by one singular simplex
`σ`, a continuous map from the standard `n`-simplex to `X`: the generator, indexed by `σ`, of the
free abelian group of singular `n`-chains in Mathlib's singular chain complex. -/
noncomputable abbrev simplexChain {n : ℕ} (σ : C(StdSimplex ℝ (Fin (n + 1)), X)) :=
  singularChains.ofSimplex ℤ n σ

/-- The `i`-th face of the standard `(n + 1)`-simplex, as a continuous map from the standard
`n`-simplex: it inserts the coordinate `0` at the index `i`. -/
noncomputable def stdFace {n : ℕ} (i : Fin (n + 2)) :
    C(StdSimplex ℝ (Fin (n + 1)), StdSimplex ℝ (Fin (n + 2))) :=
  ⟨StdSimplex.map i.succAbove, StdSimplex.continuous_map ℝ _⟩

/-- The coordinates of a point of the `i`-th face, away from the index `i`, are those of its
preimage. -/
theorem stdFace_apply_succAbove {n : ℕ} (i : Fin (n + 2)) (s : StdSimplex ℝ (Fin (n + 1)))
    (j : Fin (n + 1)) : (stdFace i s) (i.succAbove j) = s j := by
  exact Finsupp.mapDomain_apply_of_injective (Fin.succAbove_right_injective (p := i)) _ _

/-- The `i`-th coordinate vanishes on the `i`-th face. -/
theorem stdFace_apply_self {n : ℕ} (i : Fin (n + 2)) (s : StdSimplex ℝ (Fin (n + 1))) :
    (stdFace i s) i = 0 := by
  exact Finsupp.mapDomain_of_notMem_range _ _ (by rintro ⟨x, h⟩; exact i.succAbove_ne x h)

/-- The face maps of the standard simplex are injective. -/
theorem stdFace_injective {n : ℕ} (i : Fin (n + 2)) :
    Function.Injective (stdFace (n := n) i) := by
  intro s t h
  ext j
  rw [← stdFace_apply_succAbove i s j, ← stdFace_apply_succAbove i t j, h]

/-- The `i`-th face of the standard simplex is the set of its points whose `i`-th coordinate
vanishes. -/
theorem range_stdFace {n : ℕ} (i : Fin (n + 2)) :
    Set.range (stdFace (n := n) i) = {x | x i = 0} := by
  ext x
  constructor
  · rintro ⟨s, rfl⟩
    exact stdFace_apply_self i s
  · intro hx
    apply (StdSimplex.mem_range_map_iff i.succAbove x).2
    intro k hk
    rcases Fin.eq_self_or_eq_succAbove i k with rfl | ⟨j, rfl⟩
    · exact hx
    · exact absurd ⟨j, rfl⟩ hk

/-- No continuous map from the standard triangle to the real line is injective: among the
images of the three vertices one lies between the other two, and the edge joining those two
vertices takes that value as well. -/
theorem not_injective_of_stdSimplex_real (f : C(StdSimplex ℝ (Fin 3), ℝ)) :
    ¬ Function.Injective f := by
  classical
  intro hf
  have key : ∀ k i j : Fin 3, i ≠ k → j ≠ k →
      f (StdSimplex.single i) ≤ f (StdSimplex.single k) →
      f (StdSimplex.single k) ≤ f (StdSimplex.single j) → False := by
    intro k i j hik hjk h1 h2
    have hi : (StdSimplex.single i : StdSimplex ℝ (Fin 3)) ∈
        Set.range (stdFace (n := 1) k) := by
      rw [range_stdFace]
      show (StdSimplex.single i : StdSimplex ℝ (Fin 3)) k = 0
      rw [StdSimplex.weights_single, Finsupp.single_apply, ite_eq_right hik]
    have hj : (StdSimplex.single j : StdSimplex ℝ (Fin 3)) ∈
        Set.range (stdFace (n := 1) k) := by
      rw [range_stdFace]
      show (StdSimplex.single j : StdSimplex ℝ (Fin 3)) k = 0
      rw [StdSimplex.weights_single, Finsupp.single_apply, ite_eq_right hjk]
    obtain ⟨si, hsi⟩ := hi
    obtain ⟨sj, hsj⟩ := hj
    have hsub := intermediate_value_univ si sj (f.comp (stdFace k)).continuous
    have hmem : f (StdSimplex.single k) ∈
        Set.Icc (f.comp (stdFace k) si) (f.comp (stdFace k) sj) := by
      simp only [ContinuousMap.comp_apply, hsi, hsj]
      exact ⟨h1, h2⟩
    obtain ⟨s, hs⟩ := hsub hmem
    have h3 : stdFace k s = StdSimplex.single k := hf hs
    have h4 : (stdFace k s) k = 0 := stdFace_apply_self k s
    rw [h3, StdSimplex.weights_single, Finsupp.single_eq_same] at h4
    exact one_ne_zero h4
  rcases le_total (f (StdSimplex.single 0)) (f (StdSimplex.single 1)) with h01 | h10
  · rcases le_total (f (StdSimplex.single 1)) (f (StdSimplex.single 2)) with h12 | h21
    · exact key 1 0 2 (by decide) (by decide) h01 h12
    · rcases le_total (f (StdSimplex.single 0)) (f (StdSimplex.single 2)) with h02 | h20
      · exact key 2 0 1 (by decide) (by decide) h02 h21
      · exact key 0 2 1 (by decide) (by decide) h20 h01
  · rcases le_total (f (StdSimplex.single 1)) (f (StdSimplex.single 2)) with h12 | h21
    · rcases le_total (f (StdSimplex.single 0)) (f (StdSimplex.single 2)) with h02 | h20
      · exact key 0 1 2 (by decide) (by decide) h10 h02
      · exact key 2 1 0 (by decide) (by decide) h12 h20
    · exact key 1 2 0 (by decide) (by decide) h21 h10

/-- The boundary of the chain of a singular simplex is the alternating sum of the chains of its
faces. -/
theorem d_simplexChain {n : ℕ} (σ : C(StdSimplex ℝ (Fin (n + 2)), X)) :
    ((((singularChainComplexFunctor (ModuleCat.{u} ℤ)).obj
      (ModuleCat.of ℤ (ULift.{u} ℤ))).obj (TopCat.of X)).d (n + 1) n).hom (simplexChain σ) =
      ∑ i : Fin (n + 2), (-1 : ℤ) ^ (i : ℕ) • simplexChain (σ.comp (stdFace i)) := by
  unfold simplexChain
  have := SSet.ιChainComplex_d (R := ModuleCat.of ℤ (ULift.{u} ℤ))
    (TopCat.toSSet.obj (TopCat.of X)) ((TopCat.toSSetObjEquiv (TopCat.of X) (op ⦋n + 1⦌)).symm σ)
  have h2 := congrArg (fun f => f.hom (ULift.up 1 : ULift.{u} ℤ)) this
  simp only [ModuleCat.hom_comp, LinearMap.comp_apply, ModuleCat.hom_sum, ModuleCat.hom_smul,
    LinearMap.sum_apply, LinearMap.smul_apply] at h2
  exact h2

/-- The chain map induced by a continuous map `f` sends the chain of a singular simplex `σ` to
the chain of `f ∘ σ`. -/
theorem map_simplexChain {n : ℕ} (f : C(X, Y)) (σ : C(StdSimplex ℝ (Fin (n + 1)), X)) :
    ((((singularChainComplexFunctor (ModuleCat.{u} ℤ)).obj
      (ModuleCat.of ℤ (ULift.{u} ℤ))).map (TopCat.ofHom f)).f n).hom (simplexChain σ) =
      simplexChain (f.comp σ) := by
  unfold simplexChain
  have := SSet.ι_chainComplexMap_f _ _ (TopCat.toSSet.map (TopCat.ofHom f))
    (ModuleCat.of ℤ (ULift.{u} ℤ)) ((TopCat.toSSetObjEquiv (TopCat.of X) (op ⦋n⦌)).symm σ)
  have h2 := congrArg (fun g => g.hom (ULift.up 1 : ULift.{u} ℤ)) this
  simp only [ModuleCat.hom_comp, LinearMap.comp_apply] at h2
  exact h2

end AlgebraicTopology
