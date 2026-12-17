/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-11 17:52:20 +08:00
-/
import CatLib.CategoryTheory.Monoidal.AssociatorOuterAction

open CatLib

universe u
variable {G A : Type u} [Group G] [CommGroup A]
variable {ω η : G → G → G → A}

noncomputable example : DistribMulAction (OuterAut G) (AssociatorH3 G A) := inferInstance

example (e : MulAut G) (h : IsAssociatorCocycle ω) :
    (QuotientGroup.mk e : OuterAut G) • h.cohomologyClass =
      (h.comap e.symm.toMonoidHom).cohomologyClass :=
  outerAut_smul_class e h

example (hω : IsAssociatorCocycle ω) (hη : IsAssociatorCocycle η) :
    hω.outerOrbit = hη.outerOrbit ↔ ∃ f : G ≃* G,
      AssociatorCohomologous ω (fun a b c => η (f a) (f b) (f c)) :=
  hω.outerOrbit_eq_iff hη

example (ξ : AssociatorOrbit G A) :
    ∃ (ω : G → G → G → A) (h : IsAssociatorCocycle ω), h.outerOrbit = ξ :=
  exists_associatorCocycle_of_orbit ξ

#print axioms associatorPullback_class
#print axioms associatorAutAction_conj
#print axioms associatorOuterAction
#print axioms outerAut_smul_class
#print axioms IsAssociatorCocycle.outerOrbit_eq_iff
#print axioms exists_associatorCocycle_of_orbit
