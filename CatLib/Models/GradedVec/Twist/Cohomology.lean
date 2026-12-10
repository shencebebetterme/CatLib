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

end CatLib.TwistedGradedVec
