/-
Copyright 2026 Anthropic PBC. Apache-2.0.
Adapted for CatLib from quantum-topology 4934c65, Lean 4.35.
-/
module

public import Mathlib.Geometry.Convex.ConvexSpace.CompactSpaceStdSimplex
public import Mathlib.Geometry.Convex.ConvexSpace.PathConnectedSpaceStdSimplex
public import Mathlib.Geometry.Convex.ConvexSpace.ModuleTopology

@[expose] public section

/-! # Barycentric coordinates of a finite simplex

We use the same finitely supported weights as the geometric realization
functor. The scoped coercion lets us evaluate these weights at a vertex.
-/

noncomputable section

namespace Convexity.StdSimplex

variable {X Y : Type*}

scoped instance {R : Type*} [LE R] [AddCommMonoid R] [One R] :
    CoeFun (StdSimplex R X) fun _ => X → R :=
  ⟨fun w => w.weights⟩

instance [Finite X] : T2Space (StdSimplex ℝ X) :=
  (isEmbedding_toFun_comp_weights ℝ X).t2Space

/-- A probability vector on a finite set, specified in coordinates. -/
def ofFn [Fintype X] (f : X → ℝ) (hn : ∀ x, 0 ≤ f x) (ht : ∑ x, f x = 1) :
    StdSimplex ℝ X where
  weights := Finsupp.equivFunOnFinite.symm f
  nonneg := hn
  total := by rw [Finsupp.sum_fintype _ _ (fun _ => rfl)]; exact ht

@[simp]
lemma ofFn_apply [Fintype X] (f : X → ℝ) (hn ht) (x : X) : ofFn f hn ht x = f x :=
  rfl

lemma ext_fun {p q : StdSimplex ℝ X} (h : (p : X → ℝ) = q) : p = q :=
  ext (Finsupp.ext (congrFun h))

lemma continuous_into_iff [Finite X] {T : Type*} [TopologicalSpace T]
    (f : T → StdSimplex ℝ X) :
    Continuous f ↔ ∀ x, Continuous fun t => f t x :=
  (isEmbedding_toFun_comp_weights ℝ X).continuous_iff.trans continuous_pi_iff

lemma continuous_weights (X : Type*) : Continuous (fun t : StdSimplex ℝ X => (t : X → ℝ)) :=
  continuous_pi fun x => continuous_weights_apply ℝ x

/-- An affine map of finite simplices adds the weights over each fiber. -/
lemma map_apply_sum [Fintype X] [DecidableEq Y] (f : X → Y) (t : StdSimplex ℝ X) (y : Y) :
    map f t y = ∑ x with f x = y, t x := by
  rw [weights_map, Finsupp.mapDomain_fintype, Finsupp.coe_finsetSum, Finset.sum_apply,
    ← Finset.sum_eq_of_subset (s₁ := {x | f x = y}) (by simp)
      _ (fun i _ hi ↦ Finsupp.single_eq_of_ne' (by simpa using hi))]
  refine Finset.sum_congr rfl fun i hi => ?_
  obtain rfl : f i = y := by simpa using hi
  simp

end Convexity.StdSimplex
