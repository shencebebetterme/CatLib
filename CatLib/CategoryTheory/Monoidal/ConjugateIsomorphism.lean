/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 08:51:57 +08:00
-/
module

public import CatLib.CategoryTheory.Monoidal.Isomorphic

/-! # Involutions and conjugacy under a monoidal equivalence -/

@[expose] public section
namespace CatLib.MonoidallyIsomorphic
open CategoryTheory
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 650000

variable {A B C : Type*} [Category* A] [Category* B] [Category* C]
    [MonoidalCategory A] [MonoidalCategory B] [MonoidalCategory C]

theorem leftUnitor (F : A ⥤ B) [F.Monoidal] : MonoidallyIsomorphic (𝟭 A ⋙ F) F :=
  ⟨F.leftUnitor,inferInstanceAs F.leftUnitor.hom.IsMonoidal⟩

variable (e : A ≌ B) [e.functor.Monoidal] (T : B ⥤ B) [T.Monoidal]

theorem counit_action :
    letI := e.inverseMonoidal
    MonoidallyIsomorphic (e.inverse ⋙ e.functor ⋙ T ⋙ e.inverse) (T ⋙ e.inverse) := by
  let := e.inverseMonoidal
  exact ((assoc _ _ _).symm.trans ((counit e).whiskerRight _)).trans (leftUnitor _)

theorem conjugate_square (h : MonoidallyIsomorphic (T ⋙ T) (𝟭 _)) :
    letI := e.inverseMonoidal
    let F := e.functor ⋙ T ⋙ e.inverse
    MonoidallyIsomorphic (F ⋙ F) (𝟭 _) := by
  let := e.inverseMonoidal
  let F := e.functor ⋙ T ⋙ e.inverse
  have q : MonoidallyIsomorphic ((T ⋙ e.inverse) ⋙ F) e.inverse :=
    (assoc T e.inverse F).trans (((counit_action e T).whiskerLeft T).trans
      ((assoc T T e.inverse).symm.trans
        ((h.whiskerRight _).trans (leftUnitor _))))
  exact (assoc _ _ F).trans ((q.whiskerLeft _).trans (unit e).symm)

/-- An intertwiner of the conjugate descends across the equivalence. -/
theorem descend (H : A ⥤ C) (Q : C ⥤ C) [H.Monoidal] [Q.Monoidal] :
    letI := e.inverseMonoidal
    MonoidallyIsomorphic ((e.functor ⋙ T ⋙ e.inverse) ⋙ H) (H ⋙ Q) →
    MonoidallyIsomorphic ((e.inverse ⋙ H) ⋙ Q) (T ⋙ e.inverse ⋙ H) := by
  let := e.inverseMonoidal
  intro h
  exact (assoc _ _ _).trans ((h.symm.whiskerLeft _).trans ((assoc _ _ _).symm.trans
    (((counit_action e T).whiskerRight H).trans (assoc _ _ _))))

end CatLib.MonoidallyIsomorphic
