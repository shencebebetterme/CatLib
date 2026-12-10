import results.PointedAndGroupTheoretical

open CatLib CategoryTheory

universe u
variable {G k : Type u} [Group G] [Field k]

-- A coboundary twist is tensor equivalent to the trivial twist, even if j(1,1) ≠ 1.
example (j : G → G → kˣ) :
    let ω := associatorCoboundary j
    let η := fun (_ _ _ : G) => (1 : kˣ)
    let hη : IsAssociatorCocycle η := by intro a b c d; simp [η]
    ∃ e : TwistedGradedVec ω (associatorCoboundary_isCocycle j) ≌ TwistedGradedVec η hη,
      Nonempty e.functor.Monoidal ∧ e.functor.Linear k := by
  dsimp only
  apply TwistedGradedVec.equivalent_of_cohomologyClass_eq
  apply (IsAssociatorCocycle.cohomologyClass_eq_iff _ _).mpr
  exact ⟨j, fun _ _ _ => (one_mul _).symm⟩

#print axioms IsAssociatorCocycle.cohomologyClass_eq_iff
#print axioms TwistedGradedVec.equivalent_of_cohomologyClass_eq
