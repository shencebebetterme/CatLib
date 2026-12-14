import CatLib.Modular.WZW.HighestStraightening

/-! # Exact toral eigenvalues and negative generation at alcove labels -/

open CatLib CatLib.WZW CatLib.QuantumGroup Lusztig
noncomputable section
variable {t : DynkinType} {k : ℕ} (a : Weight t k)

example (i : Fin t.rank) :
    a.highestQuotient.ρ (toralBinomial (t.quantumDatum k) i 0 (t.rootOrder k i))
      a.highestVector = 0 := by
  have h := a.firstExcluded_lt_rootOrder i
  rw [a.highestVector_binomial, quantumChoose_eq_zero _ (by omega), zero_smul]

example (X : FiniteModuleRep ℂ (t.restricted k)) (x : X.V) (hx : a.IsHighest X x)
    (cyclic : ∀ y : X.V, ∃ r, X.ρ r x = y) (y : X.V) :
    ∃ f ∈ rootPart (t.quantumDatum k) .neg, X.ρ f x = y := by
  obtain ⟨r,rfl⟩ := cyclic y
  exact a.negative_action hx r

#print axioms Weight.highestVector_binomial
#print axioms Weight.highestVector_cyclic_negative
#print axioms Weight.negative_action
