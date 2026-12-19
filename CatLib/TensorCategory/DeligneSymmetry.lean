/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-19 07:59:06 +08:00
-/
module

public import CatLib.CategoryTheory.Monoidal.DeligneReflection
public import CatLib.CategoryTheory.Abelian.DeligneFunctor
public import CatLib.CategoryTheory.Abelian.DeligneSquare
public import CatLib.TensorCategory.BraidedAutoequivalence

/-! # Reindexing a braided Deligne product by a symmetry of one factor -/

@[expose] public section
noncomputable section
namespace CatLib.DeligneTensorProduct
open CategoryTheory Limits MonoidalCategory
set_option backward.isDefEq.respectTransparency false

universe u v
variable {k : Type*} [Field k] {C D : Type*} [Category* C] [Category* D]
    [Abelian C] [Abelian D] [Linear k C] [Linear k D]
    {E : Type u} [Category.{v} E] [Abelian E] [Linear k E]
    (T : DeligneTensorProduct.{v,u} k C D E)

/-- Precomposing the second variable by a linear equivalence leaves the
universal property of the Deligne product unchanged. -/
def reindexRight (d : D ≌ D) [d.functor.Linear k] : DeligneTensorProduct.{v,u} k C D E := by
  let f : RightExactLinearFunctor k C C :=
    ⟨𝟭 C,inferInstanceAs (PreservesFiniteColimits (𝟭 C)),inferInstance⟩
  let g : RightExactLinearFunctor k D D :=
    ⟨d.functor,inferInstanceAs (PreservesFiniteColimits d.functor),inferInstance⟩
  let c : C ≌ C := CategoryTheory.Equivalence.refl
  let e : E ≌ E := CategoryTheory.Equivalence.refl
  let : c.functor.Linear k := inferInstanceAs ((𝟭 C).Linear k)
  let : e.functor.Linear k := inferInstanceAs ((𝟭 E).Linear k)
  let : d.symm.functor.Linear k := inferInstanceAs (d.inverse.Linear k)
  exact T.ofSquare c d.symm e (T.tensor.precompose f g)
    (Functor.isoWhiskerRight (NatIso.prod (Iso.refl (𝟭 C)) d.counitIso) T.tensor.obj)

variable [MonoidalCategory E] [RigidCategory E] [MonoidalPreadditive E] [MonoidalLinear k E]
    [BraidedCategory E] [MonoidalCategory (C × D)] [BraidedCategory (C × D)]

theorem braided_comparison (S : DeligneTensorProduct.{v,u} k C D E)
    [T.tensor.obj.Braided] [S.tensor.obj.Braided] :
    ∃ H : LinearBraidedEquivalence k E E,
      MonoidallyIsomorphic (T.tensor.obj ⋙ H.equiv.functor) S.tensor.obj := by
  let e := T.comparison S
  let : e.functor.Linear k := (T.lift S.tensor).property.2
  let : e.functor.Additive := rightExactFunctor_le_additiveFunctor _ _ _ (T.lift S.tensor).property.1
  let i := T.comparisonTensorIso S
  let b := T.braidedOfExterior e.functor S.tensor.obj i
    (Functor.LaxBraided.braided (F := T.tensor.obj))
    (Functor.LaxBraided.braided (F := S.tensor.obj))
  exact ⟨{ equiv := e, braided := b },i,T.monoidalOfExterior_isMonoidal e.functor S.tensor.obj i⟩

end CatLib.DeligneTensorProduct
