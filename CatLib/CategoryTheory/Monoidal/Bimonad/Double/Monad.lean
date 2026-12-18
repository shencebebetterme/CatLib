/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-18 08:48:38 +08:00
-/
module

public import CatLib.CategoryTheory.Monoidal.Bimonad.Double.Free
public import CatLib.CategoryTheory.Monoidal.Bimonad.Hopf
public import CatLib.TensorCategory.Center.RelativeDimensionColimits
public import CatLib.TensorCategory.Center.RelativeRigid
public import Mathlib.CategoryTheory.Monad.Monadicity

/-! # The relative centralizer as a Hopf monad -/

@[expose] public section
noncomputable section
namespace CatLib.HopfDouble
open CategoryTheory MonoidalCategory Category
set_option backward.isDefEq.respectTransparency false
variable {D C : Type*} [Category* D] [Category* C] [MonoidalCategory C]

open Bimonad Limits

universe v
theorem beck {C D : Type*} [Category.{v} C] [Category.{v} D] {F : C ⥤ D} {U : D ⥤ C}
    (a : F ⊣ U) [CreatesColimitsOfShape WalkingParallelPair U] :
    (Monad.comparison a).IsEquivalence := by
  let _ : Monad.CreatesColimitOfIsSplitPair U := ⟨fun _ _ => by infer_instance⟩
  exact (Monad.monadicOfCreatesGSplitCoequalizers a).eqv

namespace Relative
variable [MonoidalCategory D] {U : D ⥤ C} [U.Monoidal] (P : Relative U)
    [RigidCategory C] [RigidCategory D]

scoped instance oplax : P.free.OplaxMonoidal := P.adjunction.leftAdjointOplaxMonoidal
scoped instance monoidal : P.adjunction.IsMonoidal := by
  let _ := P.adjunction.leftAdjointOplaxMonoidal
  infer_instance

abbrev monad := P.adjunction.toMonad

theorem hopf : Hopf P.monad := hopf_of_adjunction P.adjunction

instance comparison_equivalence : (Monad.comparison P.adjunction).IsEquivalence :=
  beck P.adjunction

def equivalence : RelativeCenter U ≌ P.monad.Algebra :=
  (Monad.comparison P.adjunction).asEquivalence

theorem over : P.equivalence.functor ⋙ P.monad.forget = RelativeCenter.forget U := rfl

end Relative

namespace Centralizer
variable [RigidCategory C] (Q : Centralizer (𝟭 C))

abbrev rel : Relative (𝟭 C) := Q

def free : C ⥤ Center C := Q.rel.free ⋙ (RelativeCenter.equivIdentity C).inverse

def adjunction : Q.free ⊣ Center.forget C :=
  Q.rel.adjunction.comp (RelativeCenter.equivIdentity C).symm.toAdjunction

scoped instance oplax : Q.free.OplaxMonoidal := Q.adjunction.leftAdjointOplaxMonoidal

scoped instance monoidal : Q.adjunction.IsMonoidal := by
  let _ := Q.adjunction.leftAdjointOplaxMonoidal
  infer_instance

instance comparison_equivalence : (Monad.comparison Q.adjunction).IsEquivalence :=
  beck Q.adjunction

end Centralizer
end CatLib.HopfDouble
