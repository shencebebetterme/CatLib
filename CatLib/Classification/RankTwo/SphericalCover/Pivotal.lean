/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-07 17:27:31 +08:00
-/
module

public import CatLib.TensorCategory.Basic

public import CatLib.TensorCategory.Sphericalization.SphericalCoverAbelian
public import CatLib.Classification.RankTwo.SphericalCover.Rigid

/-! # The tautological pivotal structure on the sphericalization -/

@[expose] public section
noncomputable section
namespace CatLib.RankTwo.SphericalCover

open CatLib.SphericalCover

open CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory CatLib

set_option backward.isDefEq.respectTransparency false
variable {C : Type*} [Category* C] [FusionCategory ℂ C]
  [Fintype (SimpleClass C)] (h : Fintype.card (SimpleClass C) = 2)

attribute [local instance] canonicalMonoidal coverRigid

/-- Transposing an equivariant map is transposing its ambient map. -/
theorem rightMate_val {A B : Cover h} (f : A ⟶ B) :
    (rightAdjointMate f).1 = rightAdjointMate f.1 := rfl

theorem doubleDual_map_val {A B : Cover h} (f : A ⟶ B) :
    ((doubleDual (Cover h)).map f).1 = (doubleDual C).map f.1 := rfl

/-- The double-dual tensor comparison in the cover forgets to the comparison
in the base category. -/
theorem doubleDualTensor_val (A B : Cover h) :
    (doubleDualTensor A B).hom.1 = (doubleDualTensor A.obj B.obj).hom := rfl

/-- The lift on each object is its component of the pivotal isomorphism. -/
def coverPivotal : PivotalStructure (Cover h) :=
  SelfDualSphericalization.coverPivotal (rankTwoSelfDualSimples h)

/-- The forgetful functor takes the pivot trace to the base trace of the chosen
double-dual component. -/
theorem coverPivotal_dim_val (A : Cover h) :
    ((coverPivotal h).dim A).asHom.1 = (leftQuantumTrace A.lift.1.hom).asHom := rfl

end CatLib.RankTwo.SphericalCover
