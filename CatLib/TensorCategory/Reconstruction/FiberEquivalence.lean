/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-11 19:24:35 +08:00
-/
module

public import CatLib.CategoryTheory.Monoidal.Isomorphic
public import Mathlib.CategoryTheory.Linear.LinearFunctor
public import Mathlib.Algebra.Category.ModuleCat.Monoidal.Basic

/-! # Equivalence of categories with a chosen fiber functor (EGNO 5.2.3) -/

@[expose] public section
namespace CatLib
open CategoryTheory
universe w

variable (k : Type w) [Field k] {C D E : Type*} [Category* C] [Category* D] [Category* E]
    [Preadditive C] [Preadditive D] [Preadditive E] [Linear k C] [Linear k D] [Linear k E]
    [MonoidalCategory C] [MonoidalCategory D] [MonoidalCategory E]
    (F : C ⥤ ModuleCat.{w} k) (G : D ⥤ ModuleCat.{w} k) (H : E ⥤ ModuleCat.{w} k)
    [F.Monoidal] [G.Monoidal] [H.Monoidal]

/-- The equivalences in the reconstruction theorem are linear tensor equivalences
together with a **monoidal** identification of the fiber functors. -/
def FiberEquivalent : Prop :=
  ∃ e : C ≌ D, e.functor.Linear k ∧ ∃ m : e.functor.Monoidal,
    letI := m
    MonoidallyIsomorphic F (e.functor ⋙ G)

namespace FiberEquivalent

@[refl] theorem refl : FiberEquivalent k F F := by
  refine ⟨CategoryTheory.Equivalence.refl, inferInstanceAs ((𝟭 C).Linear k),
    inferInstanceAs (𝟭 C).Monoidal, ?_⟩
  exact (show MonoidallyIsomorphic (𝟭 C ⋙ F) F from
    ⟨F.leftUnitor, inferInstanceAs F.leftUnitor.hom.IsMonoidal⟩).symm

variable {k F G H}

@[symm] theorem symm (h : FiberEquivalent k F G) : FiberEquivalent k G F := by
  obtain ⟨e, l, m, i⟩ := h
  let := e.inverseMonoidal
  refine ⟨e.symm, inferInstanceAs (e.inverse.Linear k), e.inverseMonoidal, ?_⟩
  have a : MonoidallyIsomorphic (𝟭 D ⋙ G) G :=
    ⟨G.leftUnitor, inferInstanceAs G.leftUnitor.hom.IsMonoidal⟩
  exact a.symm.trans (((MonoidallyIsomorphic.counit e).symm.whiskerRight G).trans
    ((MonoidallyIsomorphic.assoc e.inverse e.functor G).trans (i.symm.whiskerLeft e.inverse)))

@[trans] theorem trans (h : FiberEquivalent k F G) (j : FiberEquivalent k G H) :
    FiberEquivalent k F H := by
  obtain ⟨e, l, m, i⟩ := h
  obtain ⟨f, l', n, i'⟩ := j
  refine ⟨e.trans f, inferInstanceAs ((e.functor ⋙ f.functor).Linear k),
    inferInstanceAs (e.functor ⋙ f.functor).Monoidal, ?_⟩
  exact i.trans ((i'.whiskerLeft e.functor).trans
    (MonoidallyIsomorphic.assoc e.functor f.functor H).symm)

end FiberEquivalent
end CatLib
