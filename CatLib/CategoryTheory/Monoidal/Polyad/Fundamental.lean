/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-18 14:19:50 +08:00
-/
module

public import CatLib.CategoryTheory.Monoidal.Polyad.Transitive

/-! # The fundamental theorem of Hopf polyads -/

@[expose] public section
noncomputable section
namespace CatLib.Polyad
open CategoryTheory Limits MonoidalCategory
set_option backward.isDefEq.respectTransparency false
universe u v w r
variable {D : Type u} [Category.{v} D] {C : D → Type w} [∀ i, Category.{r} (C i)]
    (T : Polyad C) {i j k l : D}
open Functor.OplaxMonoidal
variable [∀ i, MonoidalCategory (C i)] [T.Comonoidal]
variable [T.Exact]
attribute [local instance] Exact.preserves
variable [∀ i, TensorExact (C i)]
attribute [local instance] TensorExact.left TensorExact.right

/-- Theorem 2.20. For the lift to remain left Hopf, no
conservativity assumption is necessary. -/
theorem lift_leftHopf (h : T.LeftHopf) : T.lift.LeftHopf := by
  intro i j k a b c p X Y
  refine @isIso_of_reflects_iso _ _ _ _ _ _ _ (Monad.forget (T.diag i)) ?_ inferInstance
  change IsIso ((T.split a X ((T.arrow b).obj Y)).f ≫ T.carrier a X ◁ (T.compose a b p Y).f)
  refine IsIso.comp_isIso' (T.left_split a h X _) ?_
  let := T.left_compose a b p h X.A Y
  let := T.left_compose a b p h ((T.F (𝟙 j)).obj X.A) Y
  apply ((T.presentation a X).map (tensorRight (T.carrier a ((T.arrow b).obj Y)))).iso
    ((T.presentation a X).map (tensorRight (T.carrier c Y)))
    ((T.F a).obj ((T.F (𝟙 j)).obj X.A) ◁ (T.compose a b p Y).f)
    ((T.F a).obj X.A ◁ (T.compose a b p Y).f)
  · exact whisker_exchange _ _
  · exact whisker_exchange _ _
  · exact (whisker_exchange _ _).symm

/-- Theorem 2.20. For the lift to remain right Hopf, no
conservativity assumption is necessary. -/
theorem lift_rightHopf (h : T.RightHopf) : T.lift.RightHopf := by
  intro i j k a b c p Y X
  refine @isIso_of_reflects_iso _ _ _ _ _ _ _ (Monad.forget (T.diag i)) ?_ inferInstance
  change IsIso ((T.split a ((T.arrow b).obj Y) X).f ≫ (T.compose a b p Y).f ▷ T.carrier a X)
  refine IsIso.comp_isIso' (T.right_split a h X _) ?_
  let := T.right_compose a b p h X.A Y
  let := T.right_compose a b p h ((T.F (𝟙 j)).obj X.A) Y
  apply ((T.presentation a X).map (tensorLeft (T.carrier a ((T.arrow b).obj Y)))).iso
    ((T.presentation a X).map (tensorLeft (T.carrier c Y)))
    ((T.compose a b p Y).f ▷ (T.F a).obj ((T.F (𝟙 j)).obj X.A))
    ((T.compose a b p Y).f ▷ (T.F a).obj X.A)
  · exact (whisker_exchange _ _).symm
  · exact (whisker_exchange _ _).symm
  · exact whisker_exchange _ _

/-- Theorem 2.22 for left Hopf polyads. -/
theorem fundamental_left (h : T.LeftHopf) (t : T.Transitive) :
    T.lift.Strong ∧ T.lift.ActionType := by
  refine ⟨?_,fun i X => T.insert_iso X,?_⟩
  · intro i j a
    refine ⟨?_,fun X Y => @isIso_of_reflects_iso _ _ _ _ _ _ _ (Monad.forget (T.diag i))
      (T.left_split a h X Y) inferInstance⟩
    let := t a
    have e := @isIso_of_reflects_iso _ _ _ _ _ _ (T.counit a).f
      (tensorLeft ((T.F a).obj (𝟙_ (C j)))) (T.left_counit a h _) inferInstance
    exact @isIso_of_reflects_iso _ _ _ _ _ _ _ (Monad.forget (T.diag i)) e inferInstance
  · intro i j k a b c p Y
    let := t a
    have e := @isIso_of_reflects_iso _ _ _ _ _ _ (T.compose a b p Y).f
      (tensorLeft ((T.F a).obj (𝟙_ (C j)))) (T.left_compose a b p h _ Y) inferInstance
    exact @isIso_of_reflects_iso _ _ _ _ _ _ _ (Monad.forget (T.diag i)) e inferInstance

/-- Theorem 2.22 for right Hopf polyads. -/
theorem fundamental_right (h : T.RightHopf) (t : T.Transitive) :
    T.lift.Strong ∧ T.lift.ActionType := by
  refine ⟨?_,fun i X => T.insert_iso X,?_⟩
  · intro i j a
    refine ⟨?_,fun X Y => @isIso_of_reflects_iso _ _ _ _ _ _ _ (Monad.forget (T.diag i))
      (T.right_split a h Y X) inferInstance⟩
    let := t.right a
    have e := @isIso_of_reflects_iso _ _ _ _ _ _ (T.counit a).f
      (tensorRight ((T.F a).obj (𝟙_ (C j)))) (T.right_counit a h _) inferInstance
    exact @isIso_of_reflects_iso _ _ _ _ _ _ _ (Monad.forget (T.diag i)) e inferInstance
  · intro i j k a b c p Y
    let := t.right a
    have e := @isIso_of_reflects_iso _ _ _ _ _ _ (T.compose a b p Y).f
      (tensorRight ((T.F a).obj (𝟙_ (C j)))) (T.right_compose a b p h _ Y) inferInstance
    exact @isIso_of_reflects_iso _ _ _ _ _ _ _ (Monad.forget (T.diag i)) e inferInstance

/-- An exact transitive one-sided Hopf polyad lifts to a strong
comonoidal pseudofunctor. -/
theorem fundamental (h : T.LeftHopf ∨ T.RightHopf) (t : T.Transitive) :
    T.lift.Strong ∧ T.lift.ActionType :=
  h.elim (fun l => T.fundamental_left l t) (fun r => T.fundamental_right r t)

end CatLib.Polyad
