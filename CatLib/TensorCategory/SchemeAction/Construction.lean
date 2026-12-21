/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-22 07:54:14 +08:00
-/
module

public import CatLib.TensorCategory.SchemeAction.Family

/-! # A regular family on the target of a normal dominant functor -/
@[expose] public section
noncomputable section
namespace CatLib
open CategoryTheory Limits MonoidalCategory Category
attribute [local instance] Abelian.hasFiniteBiproducts
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 600000
universe u
open scoped Bimonad
open Bimonad SchemeAction RelativeCenter

namespace SchemeAction
variable (k : Type u) [Field k] {C D : Type*} [Category.{u} C] [Category.{u} D]
  [FiniteTensorCategory k C] [TensorCategory k D] {F : C ⥤ D}
  [F.Additive] [F.Monoidal] [IsTensorFunctor k F] {L R : D ⥤ C} (a : L ⊣ F) (b : F ⊣ R)

def Over (F : C ⥤ D) [F.Monoidal] {H : Type u} [Ring H] [HopfAlgebra k H]
    {T : Monad D} [IsBimonad T] (s : Family k H T) : Prop :=
  letI := s.additive
  letI := s.linear
  ∃ J : C ⥤ T.Algebra, ∃ _ : J.IsEquivalence, ∃ _ : J.Monoidal, ∃ _ : J.Linear k,
    MonoidallyIsomorphic (J ⋙ T.forget) F

variable {B : Type (u+1)} [Category.{u} B] [FiniteTensorCategory k B]
  {i : B ⥤ C} [i.Monoidal] [i.Additive] [IsTensorFunctor k i]
  (s : TensorExactSequence i F)
local notation "T" => a.toMonad

include b in
theorem construct :
    letI := a.leftAdjointOplaxMonoidal
    PreservesFiniteLimits a.toMonad.toFunctor → Bimonad.Cocommutative a.toMonad →
      ∃ z : Family k (s.induced k).val a.toMonad, Over k F z ∧
        ∀ h, z.toFunctions.trace (T) h = s.inducedHom k a h := by
  let := a.leftAdjointOplaxMonoidal
  intro p h
  let r := s.regularFunctions k a h
  have q : Function.Bijective (r.trace (T)) := by
    rw [show r.trace (T) = (s.inducedHom k a).toLinearMap from
      LinearMap.ext (s.regular_trace k a h)]
    exact (s.inducedHom k a).bijective
  let := (DominantBySubobjects.iff_monad a).mp s.dominant
  let := a.isLeftAdjoint
  let := TensorFunctor.colimits k (F := F)
  let := TensorFunctor.additiveMonad a
  let := TensorFunctor.linearMonad a k
  have c := (central_iff_cocommutative k a b s.normal).mpr h
  obtain ⟨m,u,d⟩ := limits (T) r (s.normal.trivial_left k a) q (Fibre.hopf a).1
  let z : Family k (s.induced k).val (T) := {
    toFunctions := r
    finite := s.induced_finite k
    comm := ⟨⟨s.induced_comm k a b c⟩⟩
    additive := TensorFunctor.additiveMonad a
    linear := TensorFunctor.linearMonad a k
    lex := p
    rex := inferInstanceAs (PreservesFiniteColimits (L ⋙ F))
    trivial := s.normal.trivial_left k a
    dual := q
    composition := m
    section_one := u
    diagonal := d }
  exact ⟨z,⟨Monad.comparison a,TensorFunctor.monadic a,inferInstance,
    TensorFunctor.linearComparison a k,Monad.comparisonForget a,TensorFunctor.comparisonOver a⟩,
    s.regular_trace k a h⟩

end SchemeAction
end CatLib