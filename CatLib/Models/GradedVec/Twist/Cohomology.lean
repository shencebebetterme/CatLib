/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-10 10:16:14 +08:00
-/
module

public import CatLib.GroupTheory.AssociatorCohomology
public import CatLib.Models.GradedVec.Twist.Gauge

/-! # Tensor equivalence from equality of third cohomology classes -/

@[expose] public section
namespace CatLib.TwistedGradedVec
open CategoryTheory
universe u
variable {G k : Type u} [Group G] [Field k] {ω η : G → G → G → kˣ}
  (hω : IsAssociatorCocycle ω) (hη : IsAssociatorCocycle η)

/-- Equality [ω] = [η] in H³(G,kˣ) gives a k-linear tensor equivalence Vec_G^ω ≃⊗ Vec_G^η. -/
theorem equivalent_of_cohomologyClass_eq (h : hω.cohomologyClass = hη.cohomologyClass) :
    ∃ e : TwistedGradedVec ω hω ≌ TwistedGradedVec η hη, Nonempty e.functor.Monoidal ∧ e.functor.Linear k :=
  equivalent_of_cohomologous hω hη ((hω.cohomologyClass_eq_iff hη).mp h)

/-- An element ξ ∈ H³(G,kˣ) determines a category of graded spaces by choosing
a cocycle representative. Every other representative is tensor equivalent to this one. -/
noncomputable abbrev ofClass (ξ : groupCohomology (trivialAssociatorCoefficients G kˣ) 3) :=
  TwistedGradedVec (exists_associatorCocycle_of_class ξ).choose
    (exists_associatorCocycle_of_class ξ).choose_spec.choose

variable (ξ : groupCohomology (trivialAssociatorCoefficients G kˣ) 3)

/-- A representative ω of ξ gives an equivalence Vec_G^ω ≃⊗ Vec_G^ξ over k. -/
theorem equivalent_ofClass (h : hω.cohomologyClass = ξ) :
    ∃ e : TwistedGradedVec ω hω ≌ ofClass ξ, Nonempty e.functor.Monoidal ∧ e.functor.Linear k :=
  equivalent_of_cohomologyClass_eq hω (exists_associatorCocycle_of_class ξ).choose_spec.choose
    (h.trans (exists_associatorCocycle_of_class ξ).choose_spec.choose_spec.symm)

end CatLib.TwistedGradedVec
