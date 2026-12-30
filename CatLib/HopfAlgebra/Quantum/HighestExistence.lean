/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 23:25:02 +08:00
-/
module

public import CatLib.HopfAlgebra.Quantum.HighestExistenceCoefficient
public import CatLib.HopfAlgebra.Quantum.HighestExistenceFinite
public import CatLib.HopfAlgebra.Quantum.HighestExistenceModule

/-! # Existence of simple integral highest-weight modules in finite type -/

public section
namespace CatLib.QuantumGroup.Lusztig
open CategoryTheory
variable {k ι : Type} [Field k] (D : Datum k ι) [Fintype ι]

/-- Every dominant label occurs on a simple module carrying its full integral
Cartan character, including when some quantum factorials vanish. -/
theorem exists_simple_integral_highest (hc : D.toCartanDatum.IsFiniteType) (a : ι → ℕ) :
    ∃ (X : WeightModule D) (_ : Simple X) (x : X.obj.V),
      GradedHighest a X x ∧ X.HasIntegralWeights := by
  obtain ⟨f,h1,ht,he,hb,hf,hN⟩ := exists_highestCoefficient D hc a
  have hb₀ (u : Specialized D) (i : ι) (t : ℕ) :
      f (u * toralBinomial D i (-(a i : ℤ)) (t+1)) = 0 := by
    simpa only [quantumChoose_eq_zero _ (Nat.succ_pos _), zero_mul] using
      hb u i (-(a i : ℤ)) 0 (t+1) (by simp)
  let := finiteDimensional_range_vacuumOrbit D a f ht he hb₀ hN
  exact exists_simple_integral_of_coefficient D a f h1 ht he hb hf

/-- All dominant weights of a finite type datum are realizable. -/
theorem Realizable.of_finiteType (hc : D.toCartanDatum.IsFiniteType) (a : ι → ℕ) :
    Realizable D a := by
  obtain ⟨X,_,x,hx,_⟩ := exists_simple_integral_highest D hc a
  exact ⟨X,x,hx⟩

end CatLib.QuantumGroup.Lusztig
