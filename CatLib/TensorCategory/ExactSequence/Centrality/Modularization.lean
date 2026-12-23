/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-23 15:38:54 +08:00
-/
module

public import CatLib.TensorCategory.ExactSequence.Centrality.Modularization.Presentation

/-! # Central exact sequences of fusion categories and modularization -/

@[expose] public section
noncomputable section
namespace CatLib.TensorExactSequence
open CategoryTheory MonoidallyIsomorphic RelativeCenter TensorFunctor
open EquivariantObject.CenterAction
attribute [local instance] FusionCenter.centerRigid
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1200000
set_option synthInstance.maxSize 4096

universe v
variable (k : Type*) [Field k] [IsAlgClosed k] [CharZero k] {B C D : Type*}
    [Category* B] [Category.{v} C] [Category.{v} D]
    [FusionCategory k B] [FusionCategory k C] [FusionCategory k D]
    {i : B ⥤ C} [i.Monoidal] [i.Additive] [i.Linear k] {F : C ⥤ D} [F.Monoidal]
    [F.Additive] [IsTensorFunctor k F]

/-- The same group acts on the quotient and its center. The induced action on
the center, the upper exact row and both forgetful squares are fixed by W. -/
def HasModularization (i : B ⥤ C) [i.Monoidal] (F : C ⥤ D) [F.Monoidal] : Prop :=
  ∃ (G : Type) (_ : Group G) (_ : Fintype G)
    (_ : CategoricalGroupAction G D) (_ : TensorGroupAction k G D)
    (W : EquivariantObject G D ⥤ C) (_ : W.Monoidal) (_ : W.IsEquivalence) (_ : W.Linear k),
    MonoidallyIsomorphic (W ⋙ F) (EquivariantObject.forget G D) ∧ Presents k i F W

/-- Proposition 4.2 of Bruguières–Natale, with the original kernel marking i. -/
theorem modularization (s : TensorExactSequence i F) {R : D ⥤ C} (b : F ⊣ R)
    (c : Central k b) : HasModularization k i F := by
  obtain ⟨G,g,t,h⟩ := (central_iff_equivariantization k (leftFromRight b).2 b
    s.normal s.dominant).mp c
  obtain ⟨act,lin,J,m,e,l,p⟩ := h.over_target k
  let a := J.asEquivalence
  let : a.functor.Monoidal := m
  let : a.functor.Linear k := l
  let := a.inverseMonoidal
  let : a.inverse.Linear k := CategoryTheory.Equivalence.inverseLinear k a
  let U := EquivariantObject.forget G D
  have q : MonoidallyIsomorphic (a.inverse ⋙ F) U :=
    (p.whiskerLeft _).trans ((MonoidallyIsomorphic.assoc _ _ _).symm.trans
      (((counit a).whiskerRight U).trans
        ⟨U.leftUnitor,inferInstanceAs U.leftUnitor.hom.IsMonoidal⟩))
  exact ⟨G,g,t,act,lin,a.inverse,inferInstance,inferInstance,inferInstance,q,
    presents k i F a.inverse s q⟩

/-- The adjoint-free version uses normality of the relative-center functor. -/
theorem modularization_of_push (s : TensorExactSequence i F)
    (n : IsNormalTensorFunctor (push F)) : HasModularization k i F := by
  let := colimits k (F := F)
  let := FiniteRightAdjoint.isLeftAdjoint k F
  let b := Adjunction.ofIsLeftAdjoint F
  exact modularization k s b ((central_iff k (leftFromRight b).2 b s.normal).mpr n)

end CatLib.TensorExactSequence
