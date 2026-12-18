/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-18 09:26:09 +08:00
-/
module

public import CatLib.TensorCategory.ExactSequence.Monadicity
public import CatLib.CategoryTheory.Monoidal.Bimonad.Free

/-! # Exact sequences from normal faithful Hopf monads -/

@[expose] public section
noncomputable section
namespace CatLib
open CategoryTheory Limits MonoidalCategory
attribute [local instance] Abelian.hasFiniteBiproducts
set_option backward.isDefEq.respectTransparency false

namespace Bimonad

/-- Normality only tests the object obtained by applying T to the unit. -/
def Normal {C : Type*} [Category* C] [Abelian C] [MonoidalCategory C] (T : Monad C) : Prop :=
  IsSumOfTensorUnits (T.obj (𝟙_ C))

variable (k : Type*) [Field k] {C : Type*} [Category* C] [TensorCategory k C]
    (T : Monad C) [IsBimonad T] [T.toFunctor.Additive] [T.toFunctor.Linear k]
    [RigidCategory T.Algebra] [PreservesFiniteColimits T.toFunctor]

theorem normal_iff : IsNormalTensorFunctor T.forget ↔ Normal T := by
  let := algebraCategory k T
  exact IsNormalTensorFunctor.iff_left k T.adj

theorem exact_iff :
    TensorExactSequence (tensorKernel T.forget).ι T.forget ↔ Normal T ∧ T.toFunctor.Faithful := by
  have d : DominantBySubobjects T.forget ↔ T.toFunctor.Faithful :=
    DominantBySubobjects.iff_monad T.adj
  exact ⟨fun s => ⟨(normal_iff k T).mp s.normal,d.mp s.dominant⟩,fun h =>
    TensorExactSequence.of_kernel ((normal_iff k T).mpr h.1) (d.mpr h.2)⟩

section
open Functor.OplaxMonoidal
omit [T.toFunctor.Additive] [T.toFunctor.Linear k] [RigidCategory T.Algebra]
  [PreservesFiniteColimits T.toFunctor]

/-- Under Mathlib's identity-component monad isomorphism the two
opmonoidal structure maps are also recovered. -/
theorem recover :
    (∀ X, (Adjunction.adjToMonadIso T).hom.app X = 𝟙 (T.obj X)) ∧
    η T.adj.toMonad.toFunctor = η T.toFunctor ∧
    ∀ X Y, δ T.adj.toMonad.toFunctor X Y = δ T.toFunctor X Y := by
  refine ⟨fun _ => rfl,?_,fun X Y => ?_⟩
  · exact Category.comp_id _
  · exact Category.comp_id _
end

end Bimonad

open Bimonad TensorFunctor

namespace TensorExactSequence
universe v
variable (k : Type*) [Field k] {B C D : Type*} [Category* B] [Category.{v} C] [Category.{v} D]
    [TensorCategory k C] [TensorCategory k D] {i : B ⥤ C} {F : C ⥤ D}
    [F.Additive] [F.Monoidal] [IsTensorFunctor k F] (s : TensorExactSequence i F)
    {L : D ⥤ C} (a : L ⊣ F)

/-- The kernel map is retained in the comparison. This formulation
uses the category of algebras on trivial objects for the first term. -/
def Presented : Prop :=
  letI := a.leftAdjointOplaxMonoidal
  letI := additiveMonad a
  letI := linearMonad a k
  Hopf a.toMonad ∧ Normal a.toMonad ∧ a.toMonad.toFunctor.Faithful ∧
  PreservesFiniteColimits a.toMonad.toFunctor ∧
  (Monad.comparison a).IsEquivalence ∧ (Monad.comparison a).Linear k ∧
  (Monad.comparisonForget a).hom.IsMonoidal ∧
  TensorExactSequence (i ⋙ Monad.comparison a) a.toMonad.forget

include s in
theorem present : Presented k (i := i) a := by
  let := a.leftAdjointOplaxMonoidal
  let := additiveMonad a
  let := linearMonad a k
  let := colimits k (F := F)
  let := monadic a
  have h := hopf_of_adjunction a
  have n : Normal a.toMonad := s.normal.trivial_left k a
  let := ((hopf_iff a.toMonad).mp h).some
  let := rightExact k a.toMonad
  exact ⟨h,n,(DominantBySubobjects.iff_monad a).mp s.dominant,inferInstance,
    inferInstance,linearComparison a k,comparisonOver a,
    s.transport _ _ (Monad.comparisonForget a) ((normal_iff k _).mpr n)⟩

/-- The finite kernel supplies the adjoint needed in the presentation. -/
theorem presentation [FiniteTensorCategory k B] [i.Additive] [i.Monoidal] [IsTensorFunctor k i]
    (e : TensorExactSequence i F) :
    ∃ (G : D ⥤ C) (b : G ⊣ F), Presented k (i := i) b := by
  let := e.hasLeftAdjoint k
  exact ⟨_,Adjunction.ofIsRightAdjoint F,e.present k _⟩

end TensorExactSequence
end CatLib
