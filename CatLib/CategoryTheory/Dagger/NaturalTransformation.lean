/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 10:43:57 +08:00
-/
module

public import CatLib.CategoryTheory.Dagger
public import Mathlib.CategoryTheory.Functor.Category

/-! # Adjoints of natural transformations between dagger functors -/

@[expose] public section
namespace CatLib.Unitary.PreservesDagger
open CategoryTheory
variable {C D : Type*} [Category* C] [Category* D] [DaggerCategory C] [DaggerCategory D]
  {F G H : C ⥤ D} (u : PreservesDagger F) (v : PreservesDagger G) (w : PreservesDagger H)

/-- The pointwise adjoint is natural as soon as both functors preserve the dagger. -/
def adjoint (u : PreservesDagger F) (v : PreservesDagger G) (a : F ⟶ G) : G ⟶ F where
  app X := dagger (a.app X)
  naturality X Y f := by
    have e := congrArg dagger (a.naturality (dagger f))
    rw [u, v] at e
    simpa using e.symm

@[simp] theorem adjoint_app (a : F ⟶ G) (X : C) :
    (adjoint u v a).app X = dagger (a.app X) := rfl

@[simp] theorem adjoint_id : adjoint u u (𝟙 F) = 𝟙 F :=
  NatTrans.ext (funext fun X => DaggerCategory.dagger_id (F.obj X))

theorem adjoint_comp (a : F ⟶ G) (b : G ⟶ H) :
    adjoint u w (a ≫ b) = adjoint v w b ≫ adjoint u v a :=
  NatTrans.ext (funext fun X => DaggerCategory.dagger_comp (a.app X) (b.app X))

@[simp] theorem adjoint_adjoint (a : F ⟶ G) : adjoint v u (adjoint u v a) = a :=
  NatTrans.ext (funext fun X => DaggerCategory.dagger_dagger (a.app X))

end CatLib.Unitary.PreservesDagger
