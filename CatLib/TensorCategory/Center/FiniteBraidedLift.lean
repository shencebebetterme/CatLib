/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-19 16:10:08 +08:00
-/
module

public import CatLib.FusionCategory.Center.UniqueBraidedLift
public import CatLib.FusionCategory.Center.AutomorphismInduction
public import CatLib.TensorCategory.Center.FiniteInducedModules
public import CatLib.TensorCategory.Module.MoritaTensorEquivalence
public import CatLib.TensorCategory.BraidedAutoequivalence

/-! # Identifying braided lifts over finite tensor categories -/

@[expose] public section
noncomputable section
namespace CatLib.FusionCenter
open CategoryTheory MonoidalCategory Limits
set_option maxHeartbeats 1900000
set_option maxRecDepth 4096
set_option synthInstance.maxSize 4096
open Functor.LaxMonoidal
set_option backward.isDefEq.respectTransparency false

variable {k : Type*} [Field k] [IsAlgClosed k]
  {B C : Type*} [Category* B] [Category* C] [FiniteTensorCategory k B] [FiniteTensorCategory k C]
  (E : LinearBraidedEquivalence k (Center B) (Center C))
  (P : B ⥤ C) [P.Monoidal] [P.IsEquivalence] [P.Additive] [P.Linear k]
attribute [local instance] centerRigid

/-- A monoidal comparison after forgetting half-braidings lifts uniquely
as a transformation of braided equivalences. Central epimorphic covers
suffice, including in the nonsemisimple case. -/
theorem finite_lift_unique (Q : LinearBraidedEquivalence k (Center B) (Center C))
    (h : MonoidallyIsomorphic (E.equiv.functor ⋙ Center.forget C)
      (Q.equiv.functor ⋙ Center.forget C)) : E.Isomorphic Q := by
  apply monoidallyIsomorphic_of_forget_epi E.equiv.functor Q.equiv.functor _ h
  intro W
  obtain ⟨Z,q,hq⟩ := CentralEnd.exists_central_epi k (split_of_isAlgClosed C k) W
  let Y := E.equiv.functor.objPreimage Z
  let f : (E.equiv.functor.obj Y).1 ⟶ W :=
    (Center.forget C).map (E.equiv.functor.objObjPreimageIso Z).hom ≫ q
  let : Epi f := by unfold f; infer_instance
  exact ⟨Y,f,fun X => inferInstanceAs (Epi ((tensorLeft X).map f))⟩

theorem finite_induced_of_forget
    (h : MonoidallyIsomorphic (E.equiv.functor ⋙ Center.forget C) (Center.forget B ⋙ P)) :
    E.Isomorphic (linearMapEquivalence P) := by
  exact finite_lift_unique E (linearMapEquivalence P) (h.trans (induction_forget P).symm)

/-- Braided lifts coincide with induction exactly when their underlying
functors agree monoidally. The two base categories can be different. -/
theorem isInduced_iff :
    E.Isomorphic (linearMapEquivalence P) ↔
      MonoidallyIsomorphic (E.equiv.functor ⋙ Center.forget C) (Center.forget B ⋙ P) := by
  refine ⟨?_,finite_induced_of_forget E P⟩
  intro h
  change MonoidallyIsomorphic E.equiv.functor (mapEquivalence P) at h
  exact (h.whiskerRight (Center.forget C)).trans (induction_forget P)

end CatLib.FusionCenter
