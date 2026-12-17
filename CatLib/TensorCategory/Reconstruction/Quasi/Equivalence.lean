/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-11 20:33:52 +08:00
-/
module

public import CatLib.TensorCategory.Reconstruction.FiberEquivalence

/-! # Quasi-fiber functors up to twists and isomorphisms (EGNO 5.12.7)

Changing the tensor comparisons on a fixed functor is a twist. Consequently
the identification of the two functors to vector spaces is an ordinary
natural isomorphism. The equivalence of the source categories remains
strong monoidal and linear.
-/

@[expose] public section
namespace CatLib
open CategoryTheory
universe w

variable (k : Type w) [Field k] {C D E : Type*} [Category* C] [Category* D] [Category* E]
    [Preadditive C] [Preadditive D] [Preadditive E] [Linear k C] [Linear k D] [Linear k E]
    [MonoidalCategory C] [MonoidalCategory D] [MonoidalCategory E]
    (F : C ⥤ ModuleCat.{w} k) (G : D ⥤ ModuleCat.{w} k) (H : E ⥤ ModuleCat.{w} k)

/-- Equivalence of pairs in (5.26), allowing twists of the tensor comparisons. -/
def QuasiFiberEquivalent : Prop :=
  ∃ e : C ≌ D, e.functor.Linear k ∧ Nonempty e.functor.Monoidal ∧ Nonempty (F ≅ e.functor ⋙ G)

namespace QuasiFiberEquivalent

@[refl] theorem refl : QuasiFiberEquivalent k F F :=
  ⟨CategoryTheory.Equivalence.refl, inferInstanceAs ((𝟭 C).Linear k),
    ⟨inferInstanceAs (𝟭 C).Monoidal⟩, ⟨F.leftUnitor.symm⟩⟩

variable {k F G H}

@[symm] theorem symm (h : QuasiFiberEquivalent k F G) : QuasiFiberEquivalent k G F := by
  obtain ⟨e, l, ⟨m⟩, ⟨i⟩⟩ := h
  exact ⟨e.symm, inferInstanceAs (e.inverse.Linear k), ⟨e.inverseMonoidal⟩,
    ⟨G.leftUnitor.symm ≪≫ Functor.isoWhiskerRight e.counitIso.symm G ≪≫
      Functor.associator e.inverse e.functor G ≪≫ Functor.isoWhiskerLeft e.inverse i.symm⟩⟩

@[trans] theorem trans (h : QuasiFiberEquivalent k F G) (j : QuasiFiberEquivalent k G H) :
    QuasiFiberEquivalent k F H := by
  obtain ⟨e, l, ⟨m⟩, ⟨i⟩⟩ := h
  obtain ⟨f, l', ⟨n⟩, ⟨i'⟩⟩ := j
  exact ⟨e.trans f, inferInstanceAs ((e.functor ⋙ f.functor).Linear k),
    ⟨inferInstanceAs (e.functor ⋙ f.functor).Monoidal⟩,
    ⟨i ≪≫ Functor.isoWhiskerLeft e.functor i' ≪≫ (Functor.associator e.functor f.functor H).symm⟩⟩

end QuasiFiberEquivalent

variable {k F G}

/-- A monoidal isomorphism of the fiber functors in particular identifies
their underlying functors. -/
theorem FiberEquivalent.toQuasiFiberEquivalent [F.Monoidal] [G.Monoidal]
    (h : FiberEquivalent k F G) : QuasiFiberEquivalent k F G := by
  obtain ⟨e, l, m, i, _⟩ := h
  exact ⟨e, l, ⟨m⟩, ⟨i⟩⟩

end CatLib
