/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 07:27:22 +08:00
-/
module

public import Mathlib.RepresentationTheory.FDRep
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.InnerProductSpace.TensorProduct

/-! # Invariant Hermitian metrics on finite group representations

Summing a coordinate metric over the finite group gives a positive
definite invariant inner product. The unnormalised sum works over the
zero space as well. Products use the Hilbert tensor metric, so the
associator and the symmetry act by isometries.
-/

@[expose] public section
noncomputable section
namespace CatLib.FiniteGroupRepresentations
open CategoryTheory MonoidalCategory
open scoped TensorProduct InnerProductSpace
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 850000

variable {G : Type*} [Group G]

/-- A positive definite inner product preserved by each group element. -/
structure InvariantMetric (V : FDRep ℂ G) where
  core : InnerProductSpace.Core ℂ V
  invariant : ∀ (g : G) (x y : V), core.inner (V.ρ g x) (V.ρ g y) = core.inner x y

namespace InvariantMetric

/-- Sum the pullbacks of any Euclidean coordinate metric along the action. -/
def ofCoordinates [Finite G] {V : FDRep ℂ G} {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℂ E] (e : V ≃ₗ[ℂ] E) : InvariantMetric V := by
  let := Fintype.ofFinite G
  let f (g : G) (x : V) := e (V.ρ g x)
  refine ⟨{
    inner := fun x y => ∑ g, ⟪f g x, f g y⟫_ℂ
    conj_inner_symm := ?_
    re_inner_nonneg := ?_
    add_left := ?_
    smul_left := ?_
    definite := ?_ },?_⟩
  · intro x y
    simp only [map_sum,inner_conj_symm]
  · intro x
    rw [map_sum]
    exact Finset.sum_nonneg fun _ _ => inner_self_nonneg
  · intro x y z
    simp only [f,map_add,inner_add_left,Finset.sum_add_distrib]
  · intro x y r
    simp only [f,map_smul,inner_smul_left,Finset.mul_sum]
  · intro x h
    have zero : ∑ g, ‖f g x‖ ^ 2 = 0 := by
      have a := congrArg (RCLike.re (K := ℂ)) h
      rw [map_sum,map_zero] at a
      simpa only [InnerProductSpace.norm_sq_eq_re_inner (𝕜 := ℂ)] using a
    have a := (Finset.sum_eq_zero_iff_of_nonneg (fun g _ => sq_nonneg ‖f g x‖)).mp zero
    simpa [f] using a 1 (Finset.mem_univ 1)
  · intro g x y
    apply Fintype.sum_equiv (Equiv.mulRight g)
    intro a
    rw [show (Equiv.mulRight g) a = a * g from rfl]
    simp only [f,map_mul]
    rfl

/-- A choice for each representation, with no initial norm on its space. -/
def choose [Finite G] (V : FDRep ℂ G) : InvariantMetric V :=
  ofCoordinates ((Module.finBasis ℂ V).equivFun.trans (WithLp.linearEquiv 2 ℂ _).symm)

/-- The standard metric on the tensor unit. -/
def one (G : Type*) [Group G] : InvariantMetric (𝟙_ (FDRep ℂ G)) where
  core := InnerProductSpace.toCore (E := ℂ)
  invariant _ _ _ := rfl

variable {V W : FDRep ℂ G}

/-- The underlying vector space tagged by the choice of invariant metric. -/
def Space (_p : InvariantMetric V) := (V : Type)

instance (p : InvariantMetric V) : NormedAddCommGroup p.Space :=
  let := p.core
  InnerProductSpace.Core.toNormedAddCommGroup (𝕜 := ℂ) (F := V)

instance (p : InvariantMetric V) : InnerProductSpace ℂ p.Space :=
  InnerProductSpace.ofCore p.core.toCore

instance (p : InvariantMetric V) : FiniteDimensional ℂ p.Space :=
  inferInstanceAs (FiniteDimensional ℂ V)

/-- The action is by linear isometries. -/
def isometry (p : InvariantMetric V) (g : G) : p.Space →ₗᵢ[ℂ] p.Space :=
  LinearMap.isometryOfInner (E := p.Space) (V.ρ g) (p.invariant g)

/-- The product metric is invariant under the diagonal action. -/
def tensor (p : InvariantMetric V) (q : InvariantMetric W) : InvariantMetric (V ⊗ W) := by
  refine ⟨InnerProductSpace.toCore (E := p.Space ⊗[ℂ] q.Space),?_⟩
  intro g x y
  exact TensorProduct.inner_map_map (p.isometry g) (q.isometry g) x y

end InvariantMetric
end CatLib.FiniteGroupRepresentations
