/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 12:46:21 +08:00
-/
import CatLib.CategoryTheory.Semisimple.ScalarIso
import CatLib.CategoryTheory.Monoidal.ScalarTensor

/-! Scalar extension and tensoring without splitting assumptions. -/

open CategoryTheory MonoidalCategory CatLib
noncomputable section
variable {C D : Type*} [Category* C] [Category* D] [Abelian C] [Preadditive D]
    (ss : ∀ X : C, IsFiniteSemisimple X)

include ss in
example (F G : C ⥤ D) [F.Additive] [G.Additive]
    (v : ∀ i : SimpleClass C, F.obj i.rep ≅ G.obj i.rep)
    (h : ∀ (i : SimpleClass C) (f : i.rep ⟶ i.rep),
      F.map f ≫ (v i).hom = (v i).hom ≫ G.map f) :
    ∃! e : F ≅ G, ∀ i : SimpleClass C, e.hom.app i.rep = (v i).hom :=
  (Semisimple.existsUnique_iso_iff ss F G v).mpr h

variable (k : Type*) [Semiring k] [Linear k C]

example (s : SimpleClass C → kˣ) (i : SimpleClass C) :
    (TensorIdentityAut.isoOfScalars k ss s).hom.app i.rep = (s i : k) • 𝟙 i.rep :=
  TensorIdentityAut.isoOfScalars_app k ss s i

example [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C]
    (X Y : C) (a b : k) :
    (a • 𝟙 X) ⊗ₘ (b • 𝟙 Y) = (a * b) • 𝟙 (X ⊗ Y) :=
  TensorIdentityAut.tensor_scalars X Y a b

#print axioms CatLib.Semisimple.existsUnique_iso_iff
#print axioms CatLib.TensorIdentityAut.isoOfScalars_app
#print axioms CatLib.TensorIdentityAut.tensor_scalars
