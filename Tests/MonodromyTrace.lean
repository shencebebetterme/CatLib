import CatLib.TQFT.MonodromyTrace

/-! Changing a based lift of the monodromy and gluing by an inner automorphism. -/

open CatLib.TQFT.FiniteGauge
variable {Γ : Type*} [Group Γ] (G : Type*) [Group G] [Finite G] [Finite (Γ →* G)]

example (a : Γ) : partition (monodromyGroup (MulAut.conj a)) G =
    (Module.finrank ℚ (States ℚ Γ G) : ℚ) := by
  rw [monodromy_trace, stateRepresentation_inner, LinearMap.trace_one]

example (a : Γ) (e : MulAut Γ) :
    partition (monodromyGroup (MulAut.conj a * e)) G =
      LinearMap.trace ℚ _ (stateRepresentation ℚ G Γ e) := by
  rw [monodromy_trace, stateRepresentation_conj_mul]

#print axioms stateRepresentation
#print axioms stateRepresentation_apply
#print axioms stateRepresentation_inner
#print axioms stateRepresentation_conj_mul
#print axioms monodromy_trace_mul
#print axioms monodromy_trace
#print axioms invariant_of_monodromy
