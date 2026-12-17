/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-11 22:50:22 +08:00
-/
module

public import CatLib.Models.FiniteGroupRepresentations.FiberPair
public import CatLib.Models.FiniteGroupRepresentations.TwistFiber
public import CatLib.RepresentationTheory.Projective.Normalization
public import CatLib.TensorCategory.Module.FiberVecEquivalence

/-! # Gauge classes of twists of the group algebra (EGNO 7.12.24)

Associate to a twist its tensor functor to vector spaces, then classify
the resulting module category by a stabilizer and its projective action.
The characterization on representatives identifies both directions of
the bijection and makes independence of all choices explicit.
-/

@[expose] public section
noncomputable section
namespace CatLib.FiniteGroupRepresentations
open CategoryTheory MonoidalCategory ProjectiveRep
open scoped MonoidAlgebra
set_option backward.isDefEq.respectTransparency false

universe u
variable {k G : Type u} [Field k] [Group G] [Finite G]
  (P Q : FiniteFiberFunctor k (FDRep k G)) (B D : ProjectiveRep.Pair k G)

variable {P Q B D}

theorem RealizesPair.of_iso (h : RealizesPair P B) (i : Q ≈ P) : RealizesPair Q B := by
  obtain ⟨E, _⟩ := (FiniteFiberFunctor.vecEquivalence_iff Q P).mp i
  exact ⟨E.trans h.some⟩

theorem RealizesPair.unique_fiber (h : RealizesPair P B) (h' : RealizesPair Q B) :
    P ≈ Q := by
  let E := h.some.trans h'.some.inverse
  exact (FiniteFiberFunctor.vecEquivalence_iff P Q).mpr
    ⟨E, ModuleFunctor.linearOfAction k E.toModuleFunctor⟩

variable [IsAlgClosed k]

/-- The subgroup and class of the multiplier attached to a fiber functor. -/
def pairClass (P : FiniteFiberFunctor k (FDRep k G)) : ProjectiveRep.Pair.Classes k G :=
  (exists_pair P).choose.classOf

theorem pairClass_eq_iff (P : FiniteFiberFunctor k (FDRep k G)) (B : ProjectiveRep.Pair k G) :
    pairClass P = B.classOf ↔ RealizesPair P B :=
  ⟨(exists_pair P).choose_spec.of_eq, (exists_pair P).choose_spec.unique⟩

variable (k G)

/-- Classify the fiber functors on a fixed representation category using
linear module equivalences with projective representations. -/
def fiberPairClassification :
    FiniteFiberFunctor.Classes k (FDRep k G) ≃ ProjectiveRep.Pair.Classes k G := by
  let f : FiniteFiberFunctor.Classes k (FDRep k G) → ProjectiveRep.Pair.Classes k G :=
    Quotient.lift pairClass fun P Q i =>
      (pairClass_eq_iff P _).mpr ((exists_pair Q).choose_spec.of_iso i)
  refine Equiv.ofBijective f ⟨?_, ?_⟩
  · intro p q
    induction p using Quotient.inductionOn with
    | _ P =>
      induction q using Quotient.inductionOn with
      | _ Q =>
        intro e
        exact Quotient.sound (((pairClass_eq_iff P _).mp e).unique_fiber (exists_pair Q).choose_spec)
  · intro b
    obtain ⟨B, rfl⟩ := ProjectiveRep.Pair.classOf_surjective b
    obtain ⟨P, h⟩ := exists_fiber_of_pair B
    exact ⟨⟦P⟧, (pairClass_eq_iff P B).mpr h⟩

/-- EGNO 7.12.24. Twists up to gauge are classified by conjugacy classes
of subgroups with a nondegenerate class in degree two. -/
def twistPairClassification :
    BialgebraTwist.Classes k k[G] ≃ ProjectiveRep.Pair.Classes k G :=
  (twistFiberClassification k G).trans (fiberPairClassification k G)

/-- The correspondence sends precisely the twists realizing a given
projective representation category to that pair's conjugacy class. -/
theorem twistPairClassification_eq_iff (J : BialgebraTwist k k[G]) (B : ProjectiveRep.Pair k G) :
    twistPairClassification k G ⟦J⟧ = B.classOf ↔ RealizesPair (twistFiber k G J) B :=
  pairClass_eq_iff (twistFiber k G J) B

/-- The inverse takes a nondegenerate pair to the gauge class of any
twist with this module category. -/
theorem twistPairClassification_symm_eq_iff (B : ProjectiveRep.Pair k G) (J : BialgebraTwist k k[G]) :
    (twistPairClassification k G).symm B.classOf = ⟦J⟧ ↔ RealizesPair (twistFiber k G J) B := by
  rw [Equiv.symm_apply_eq, eq_comm, twistPairClassification_eq_iff]

end CatLib.FiniteGroupRepresentations
