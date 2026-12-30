/-
Copyright 2026 Anthropic PBC. Apache-2.0.
Adapted for CatLib from quantum-topology cc485809, Lean 4.35.
-/
module

public import CatLib.HopfAlgebra.Cohomology.EvenGenerators
public import CatLib.HopfAlgebra.Cohomology.Coinduction
public import CatLib.HopfAlgebra.Cohomology.Descent.Descent
public import CatLib.HopfAlgebra.Cohomology.GeneralLinear.Classes
public import CatLib.HopfAlgebra.Cohomology.Norm.Group
public import CatLib.HopfAlgebra.Cohomology.Norm.NormClass
public import CatLib.HopfAlgebra.Cohomology.SemisimpleClasses
public import CatLib.HopfAlgebra.Cohomology.Structure.Embedding
public import CatLib.HopfAlgebra.Cohomology.Structure.Smash
public import CatLib.HopfAlgebra.Cohomology.Structure.Splitting

@[expose] public section
open CatLib

/-!
# Finite generation of the cohomology of finite group schemes

* `HopfCohomology.of_isCocomm`: the theorem.
-/

noncomputable section

universe u

open CategoryTheory Abelian
open scoped ModuleCat TensorProduct

namespace CatLib.HopfCohomology

/-- In characteristic `p` a split cocommutative Hopf algebra has finite cohomology: it is the
smash product of a group with a Hopf subalgebra of a Frobenius kernel of a general linear
group. -/
theorem hasFiniteCohomology_of_split (k H : Type u) [Field k] [Ring H] [HopfAlgebra k H]
    [FiniteDimensional k H] [Coalgebra.IsCocomm k H] (p : ℕ) [Fact p.Prime] [CharP k p]
    (hsplit : ∀ m : Ideal (Hopf.Dual k H),
      m.IsMaximal → Function.Surjective (algebraMap k (Hopf.Dual k H ⧸ m))) :
    HasFiniteCohomology k H := by
  have : Fintype (GroupLike k H) := Fintype.ofFinite _
  obtain ⟨K, _, _, _, _, hloc, ⟨D⟩⟩ := exists_smashData hsplit
  obtain ⟨n, r, ψ, -, hψ⟩ := exists_injective_distribution p hloc
  exact D.hasFiniteCohomology_of_norm (hasFiniteCohomology_monoidAlgebra k (GroupLike k H))
    ((GeneralLinear.hasFiniteCohomology_distribution k (Fin n) p r).of_injective ψ hψ)
    D.exists_norm

/-- **Finite-dimensional cocommutative Hopf algebras have finite cohomology.** -/
theorem hasFiniteCohomology_of_isCocomm (k H : Type u) [Field k] [Ring H] [HopfAlgebra k H]
    [FiniteDimensional k H] [Coalgebra.IsCocomm k H] : HasFiniteCohomology k H := by
  obtain ⟨p, hp⟩ := CharP.exists k
  rcases CharP.char_is_prime_or_zero k p with hprime | rfl
  · obtain ⟨L, _, _, _, b, hb⟩ := exists_finiteDimensional_split (k := k) (H := H)
    have : Fact p.Prime := ⟨hprime⟩
    have : CharP L p := charP_of_injective_algebraMap' k p
    exact HasFiniteCohomology.of_baseChange L (hasFiniteCohomology_of_split L (L ⊗[k] H) p
      (surjective_algebraMap_of_splits L b hb))
  · have := CharP.charP_to_charZero k
    have := isSemisimpleRing_of_isCocomm (k := k) (H := H)
    exact hasFiniteCohomology_of_isSemisimpleRing

/-- Friedlander–Suslin for arbitrary fields, including modular characteristic.
The action on the Yoneda algebra is graded central by `extAction_mul_of`. -/
theorem of_isCocomm (k H : Type u) [Field k] [Ring H] [HopfAlgebra k H]
    [FiniteDimensional k H] [Coalgebra.IsCocomm k H] : FiniteGeneration k H :=
  (hasFiniteCohomology_of_isCocomm k H).finiteGeneration

end CatLib.HopfCohomology
end
