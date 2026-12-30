/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-27 15:47:21 +08:00
-/
module

import CatLib.HopfAlgebra.Cohomology.Taft
import CatLib.HopfAlgebra.Cohomology.Cocommutative
import CatLib.HopfAlgebra.Cohomology.QuantumLinear
import CatLib.HopfAlgebra.Cohomology.TensorProduct
import CatLib.HopfAlgebra.Cohomology.AbelianGroup
import Mathlib.GroupTheory.SpecificGroups.Alternating
import Mathlib.Algebra.Field.ZMod

/-! # Hopf cohomology on both sides of the semisimple case -/

open CategoryTheory CategoryTheory.Abelian CatLib CatLib.HopfCohomology
open scoped ModuleCat

noncomputable section
universe u
variable (k H : Type u) [Field k] [Ring H]

example [Bialgebra k H] (M : ModuleCat.{u} H) (i j : ℕ)
    (a : Ext (trivial k H) (trivial k H) i) (v : Ext M M j) :
    extAction k M (YonedaAlgebra.of i a) * YonedaAlgebra.of j v =
      (-1 : k) ^ (i*j) • (YonedaAlgebra.of j v * extAction k M (YonedaAlgebra.of i a)) :=
  extAction_mul_of k M a v

/-- Friedlander–Suslin has no characteristic or dimension invertibility hypothesis. -/
example [HopfAlgebra k H] [FiniteDimensional k H] [Coalgebra.IsCocomm k H]
    (M : ModuleCat.{u} H) [FiniteDimensional k M] :
    Algebra.FiniteType k (CohomologyAlgebra k H) ∧
    ∃ (m : ℕ) (g : Fin m → YonedaAlgebra M), ∀ x : YonedaAlgebra M,
      ∃ a : Fin m → CohomologyAlgebra k H, x = ∑ i, extAction k M (a i) * g i :=
  ⟨(of_isCocomm k H).finiteType, (of_isCocomm k H).exists_generators M⟩

/-- Characteristic three divides both the group order and its commutator order. -/
example : FiniteGeneration (ZMod 3) (MonoidAlgebra (ZMod 3) (Equiv.Perm (Fin 3))) :=
  of_isCocomm _ _

example [CharZero k] [HopfAlgebra k H] [FiniteDimensional k H] [Coalgebra.IsCocomm k H] :
    Algebra.FiniteType k (CohomologyAlgebra k H) :=
  (of_cocomm_charZero k H).finiteType

example (p : ℕ) [Fact p.Prime] :
    Algebra.FiniteType (ZMod p) (CohomologyAlgebra (ZMod p)
      (MonoidAlgebra (ZMod p) (Multiplicative (ZMod p)))) :=
  (of_cyclic (ZMod p) (Multiplicative (ZMod p))).finiteType

example [HopfAlgebra k H] {n : ℕ} {q : k}
    (T : TaftGenerators (Bialgebra.counitAlgHom k H) n q)
    (M : ModuleCat.{u} H) [FiniteDimensional k M] :
    ∃ (m : ℕ) (g : Fin m → YonedaAlgebra M), ∀ x : YonedaAlgebra M,
      ∃ a : Fin m → CohomologyAlgebra k H, x = ∑ i, extAction k M (a i) * g i :=
  (of_taft T).exists_generators M

/-- No condition on the elementary abelian rank. -/
example (p r : ℕ) [Fact p.Prime] :
    FiniteGeneration (ZMod p) (MonoidAlgebra (ZMod p) (Fin r → Multiplicative (ZMod p))) :=
  of_commGroup _ _

/-- The symmetric group of degree three is nonabelian and the characteristic
divides its order. The sign kernel has order three. -/
example : FiniteGeneration (ZMod 2) (MonoidAlgebra (ZMod 2) (Equiv.Perm (Fin 3))) := by
  apply of_abelian_quotient Equiv.Perm.sign (Equiv.Perm.sign_surjective _)
  rw [← alternatingGroup_eq_sign_ker, nat_card_alternatingGroup, Nat.card_fin]
  decide

open scoped TensorProduct

example [HopfAlgebra k H] {n m : ℕ} {q r : k}
    (T : TaftGenerators (Bialgebra.counitAlgHom k H) n q)
    (B : Type u) [Ring B] [HopfAlgebra k B]
    (U : TaftGenerators (Bialgebra.counitAlgHom k B) m r) :
    FiniteGeneration k (H ⊗[k] B) :=
  ((HasTensorPeriods.of_taft T).tensor (HasTensorPeriods.of_taft U)).finiteGeneration

example [HopfAlgebra k H] [FiniteDimensional k H] (x : H) (hx : Algebra.adjoin k {x} = ⊤)
    (G : Type u) [CommGroup G] [Finite G] :
    FiniteGeneration k (H ⊗[k] MonoidAlgebra k G) := by
  have h : HasTensorPeriods k (MonoidAlgebra k G) :=
    HasTensorPeriods.of_abelian_quotient (MonoidHom.id G) Function.surjective_id (by simp)
  exact ((HasTensorPeriods.of_monogenic k H x hx).tensor h).finiteGeneration

#print axioms CatLib.YonedaAlgebra.interchange
#print axioms CatLib.HopfCohomology.extAction_mul_of
#print axioms CatLib.HopfCohomology.graded_commutative
#print axioms CatLib.HopfCohomology.of_isCocomm
#print axioms CatLib.HopfCohomology.of_cocomm_charZero
#print axioms CatLib.HopfCohomology.of_cyclic
#print axioms CatLib.HopfCohomology.of_taft
#print axioms CatLib.HopfCohomology.of_periods
#print axioms CatLib.HopfCohomology.of_commGroup
#print axioms CatLib.HopfCohomology.of_commutator
#print axioms CatLib.HopfCohomology.HasTensorPeriods.tensor

/-- Linking scalars and the dimension of the Hopf algebra are unrestricted. -/
example [HopfAlgebra k H] [FiniteDimensional k H] [IsAlgClosed k] [CharZero k]
    {Γ : Type u} [CommGroup Γ] [Fintype Γ] {m : ℕ}
    {F : HopfCohomology.Pointed.SkewFamily k H Γ (Fin m)}
    (hp : IsPointedCoalgebra k H) (hF : F.IsMaximal)
    (hG : ∀ g, IsGroupLikeElem k g → g ∈ Set.range F.group)
    (horder : ∀ p : ℕ, p.Prime → p < 11 → ¬p ∣ Nat.card Γ)
    (h : ∀ i j, i ≠ j → F.braiding i j * F.braiding j i = 1)
    (M : ModuleCat.{u} H) [FiniteDimensional k M] :
    Algebra.FiniteType k (CohomologyAlgebra k H) ∧
    ∃ (n : ℕ) (g : Fin n → YonedaAlgebra M), ∀ x : YonedaAlgebra M,
      ∃ a : Fin n → CohomologyAlgebra k H, x = ∑ i, extAction k M (a i) * g i := by
  have fg := of_quantumLinear hp hF hG horder h
  exact ⟨fg.finiteType, fg.exists_generators M⟩

#print axioms CatLib.HopfCohomology.Pointed.exists_cartan_firstLayer
#print axioms CatLib.HopfCohomology.Pointed.CartanTypeDatum.finrank_nullQuotient
#print axioms CatLib.HopfCohomology.Pointed.finrank_nullQuotient_of_constant
#print axioms CatLib.HopfCohomology.Pointed.SkewFamily.IsMaximal.exists_gradedDual
#print axioms CatLib.HopfCohomology.of_pointed_of_positivePBW
#print axioms CatLib.HopfCohomology.of_pointed_quantumLinear
