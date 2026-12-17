/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-11 11:55:12 +08:00
-/
import CatLib.FusionCategory.Rigidity.SecondVanishing

/-! Conventional vanishing and rigidity for a linear tensor functor. -/

open CategoryTheory CatLib CatLib.DavydovYetter

variable (k : Type*) [Field k] [IsAlgClosed k] [CharZero k] {C D : Type*}
    [Category* C] [Category* D] [FusionCategory k C] [FusionCategory k D]
    (F : C ⥤ D) [F.Monoidal] [F.Additive] [F.Linear k]

example : Subsingleton (H2 F k) := subsingleton_H2 k F

example (t : TwoCochain F) (ht : d₂ F k t = 0) : ∃ a : F ⟶ F, d₁ F k a = t :=
  twoCocycle_exact k F t ht

example (x y : TensorDeformation F) : x.Gauge y := tensor_infinitesimal_rigidity k F x y

example (x : FormalDeformation F) :
    ∃ e : formalLift F ≅ formalLift F,
      (∀ X, FormalSeries.coeff (e.hom.app X) 0 = 𝟙 (F.obj X)) ∧ x.Trivializes e :=
  tensor_formal_rigidity k F x

#print axioms cochainEndEquiv
#print axioms cochainEndEquiv_app
#print axioms coefficientEquiv
#print axioms coefficientEquiv_app
#print axioms exists_average
#print axioms Averages.unique
#print axioms Averages.whiskerRight
#print axioms twoCocycle_exact
#print axioms subsingleton_H2
#print axioms tensor_infinitesimal_rigidity
#print axioms tensor_formal_rigidity
