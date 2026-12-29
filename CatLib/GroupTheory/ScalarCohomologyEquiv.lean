/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-29 12:41:56 +08:00
-/
module

public import CatLib.GroupTheory.FourCocyclePullback

/-! # Isomorphic groups with the same scalar coefficients

The equivalence is the ordinary pullback of cohomology classes, evaluated
directly on associators and on four-dimensional obstruction cocycles.
-/

@[expose] public section
noncomputable section
namespace CatLib
open CategoryTheory groupCohomology
universe u
variable {G H : Type u} [Group G] [Group H]

/-- A relabelling of the group induces an additive equivalence of scalar cohomology. -/
def scalarPullbackEquiv (A : Type u) [CommGroup A] (e : G ≃* H) (n : ℕ) :
    groupCohomology (trivialAssociatorCoefficients H A) n ≃+
      groupCohomology (trivialAssociatorCoefficients G A) n :=
  (groupCohomology.mapIso (A := trivialAssociatorCoefficients G A)
    (B := trivialAssociatorCoefficients H A) e.symm (LinearEquiv.refl _ _) (fun _ => rfl)
    n).toLinearEquiv.toAddEquiv

variable {A : Type u} [CommGroup A]

theorem scalarPullbackEquiv_apply (e : G ≃* H) (n : ℕ)
    (x : groupCohomology (trivialAssociatorCoefficients H A) n) :
    scalarPullbackEquiv A e n x = scalarPullback A e.toMonoidHom n x := rfl

theorem IsAssociatorCocycle.pullbackEquiv_class {ω : H → H → H → A}
    (h : IsAssociatorCocycle ω) (e : G ≃* H) :
    scalarPullbackEquiv A e 3 h.cohomologyClass = (h.comap e.toMonoidHom).cohomologyClass :=
  h.pullback_class e.toMonoidHom

theorem IsFourCocycle.pullbackEquiv_class {ω : H → H → H → H → A}
    (h : IsFourCocycle ω) (e : G ≃* H) :
    scalarPullbackEquiv A e 4 h.cohomologyClass = (h.comap e.toMonoidHom).cohomologyClass :=
  h.pullback_class e.toMonoidHom

end CatLib
