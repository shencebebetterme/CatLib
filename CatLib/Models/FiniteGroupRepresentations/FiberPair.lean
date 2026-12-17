/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-11 22:47:32 +08:00
-/
module

public import CatLib.Models.FiniteGroupRepresentations.ModuleClassification
public import CatLib.RepresentationTheory.Projective.Pair
public import CatLib.RepresentationTheory.Projective.ConjugateEquivalence
public import CatLib.RepresentationTheory.Projective.ConjugateOfEquivalence
public import CatLib.TensorCategory.Module.OrbitHomFiber
public import CatLib.TensorCategory.Module.ModuleEquivalenceComposition

/-! # Fiber functors and nondegenerate pairs

The relation used in EGNO 7.12.24 is equivalence of module categories,
with the acting category fixed. Both directions are proved before
passing to equivalence classes.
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

/-- The action on vector spaces attached to the fiber functor is the
one on projective representations attached to the pair. Linearity follows
from compatibility with the action. -/
def RealizesPair : Prop :=
  Nonempty (ModuleEquivalence (FDRep k G) P.Vec (ProjectiveRep B.ψ))

/-- Every fiber functor yields a pair. Its multiplier is nondegenerate
because the underlying category of its projective representations is Vec. -/
theorem exists_pair [IsAlgClosed k] : ∃ B : ProjectiveRep.Pair k G, RealizesPair P B := by
  obtain ⟨H, ψ, hψ, h1, E, _⟩ := exists_projectiveRep_equivalence k G
    (FiniteFiberFunctor.Vec.exact P) (FiniteFiberFunctor.Vec.indecomposable P)
    ⟨_, FiniteFiberFunctor.Vec.nonzero P⟩
  have nd := nondegenerate_of_equivalence hψ h1
    (E.toFunctor.asEquivalence.symm.trans (FiniteFiberFunctor.Vec.equivalence P))
  exact ⟨⟨H, ψ, hψ, h1, nd⟩, ⟨E⟩⟩

/-- Conversely a nondegenerate pair yields a fiber functor. -/
theorem exists_fiber_of_pair [IsAlgClosed k] :
    ∃ P : FiniteFiberFunctor k (FDRep k G), RealizesPair P B := by
  let := finiteTensorCategory k G
  let : Simple (𝟙_ (FDRep k G)) := RingCategory.simpleUnit k
  let := abelian B.cocycle B.normalized
  let := linearModuleCategory B.cocycle B.normalized
  obtain ⟨E, he⟩ := (nondegenerate_iff B.cocycle B.normalized).mp B.nondegenerate
  obtain ⟨P, e, _⟩ := OrbitHom.exists_fiber k (FDRep k G) E
  exact ⟨P, ⟨e.inverse⟩⟩

variable {P Q B D}

/-- Two choices for the same action give conjugate subgroups with the
same transported cohomology class. -/
theorem RealizesPair.unique (h : RealizesPair P B) (h' : RealizesPair P D) :
    B.classOf = D.classOf := by
  let := Fintype.ofFinite G
  exact (ProjectiveRep.Pair.classOf_eq_iff B D).mpr
    (conjugate_of_equivalence B.cocycle B.normalized D.cocycle D.normalized
      (h.some.inverse.trans h'.some))

/-- Changing subgroup and multiplier within the conjugacy class does
not change which action on vector spaces occurs. -/
theorem RealizesPair.of_eq (h : RealizesPair P B) (e : B.classOf = D.classOf) :
    RealizesPair P D := by
  have hc := (ProjectiveRep.Pair.classOf_eq_iff B D).mp e
  obtain ⟨T, _⟩ := hc.symm.equivalence_of_normalized D.normalized B.normalized
  exact ⟨h.some.trans T⟩

end CatLib.FiniteGroupRepresentations
