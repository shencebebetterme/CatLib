/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-29 13:45:53 +08:00
-/
module

public import CatLib.HopfAlgebra.Quantum.HighestWeight.WeylInvariants
public import CatLib.LieTheory.HighestWeight.ClebschGordan
public import CatLib.Models.SlTwo.GenericFinite

/-! # Rank-one specialization of the Weyl character ring

Evaluation at the single node identifies the weight lattice with the integers.
The resulting group-ring isomorphism sends a simple reflection to inversion,
and the two terms of a Weyl alternant to opposite Laurent monomials.
-/

@[expose] public section
noncomputable section
namespace CatLib.SlTwo.Generic
open QuantumGroup QuantumGroup.CartanDatum LaurentPolynomial

/-- The integral Laurent polynomials fixed by inversion. -/
def inversionInvariants : Subring (LaurentPolynomial ℤ) :=
  (invert (R := ℤ)).toRingEquiv.toRingHom.eqLocus (RingHom.id _)

/-- Evaluation at the unique node, extended from weights to formal characters. -/
def weightEquiv : AddMonoidAlgebra ℤ (Fin 1 → ℤ) ≃+* LaurentPolynomial ℤ :=
  AddMonoidAlgebra.mapDomainRingEquiv ℤ (AddEquiv.funUnique (Fin 1) ℤ)

@[simp] theorem weightEquiv_coeff (a : AddMonoidAlgebra ℤ (Fin 1 → ℤ)) (z : ℤ) :
    (weightEquiv a).coeff z = a.coeff (fun _ => z) := by
  rw [weightEquiv, AddMonoidAlgebra.coeff_mapDomainRingEquiv, Finsupp.equivMapDomain_apply]
  rfl

variable (D : Datum ℂ (Fin 1))

private theorem reflection (i : Fin 1) (x : Fin 1 → ℤ) : D.simpleReflection i x = -x := by
  funext j
  rw [Subsingleton.elim j i]
  simp only [simpleReflection, Pi.sub_apply, Pi.smul_apply, simpleRoot, D.diag, smul_eq_mul,
    Pi.neg_apply]
  omega

theorem weightEquiv_reflection (i : Fin 1) (a : AddMonoidAlgebra ℤ (Fin 1 → ℤ)) :
    weightEquiv (AddMonoidAlgebra.mapDomain (D.simpleReflection i) a) = invert (weightEquiv a) := by
  apply LaurentPolynomial.ext
  intro z
  rw [invert_apply, weightEquiv_coeff, weightEquiv_coeff, D.coeff_mapDomain_simpleReflection,
    reflection]
  rfl

/-- The Weyl-invariant character ring in rank one is exactly the inversion
invariants, integrally. -/
def characterEquiv : D.weylInvariants ≃+* inversionInvariants :=
  weightEquiv.restrict _ _ fun a => by
    change (∀ i, AddMonoidAlgebra.mapDomain (D.simpleReflection i) a = a) ↔
      invert (weightEquiv a) = weightEquiv a
    exact ⟨fun h => (weightEquiv_reflection D 0 a).symm.trans (congrArg weightEquiv (h 0)),
      fun h i => weightEquiv.injective ((weightEquiv_reflection D i a).trans h)⟩

@[simp] theorem characterEquiv_apply (a : D.weylInvariants) :
    (characterEquiv D a).val = weightEquiv a.val := rfl

private theorem weylGroup_cases (w : D.weylGroup) :
    w.val = 1 ∨ w.val = D.simpleReflectionEquiv 0 := by
  refine D.weylGroup_induction (p := fun g => g = 1 ∨ g = D.simpleReflectionEquiv 0)
    (.inl rfl) ?_ w.property
  intro i g _ ih
  rw [Subsingleton.elim i 0]
  rcases ih with rfl | rfl
  · exact .inr (mul_one _)
  · left
    exact (congrArg (· * D.simpleReflectionEquiv 0) (D.simpleReflectionEquiv_inv 0).symm).trans
      (inv_mul_cancel _)

/-- A rank-one alternant consists of the original weight and its negative. -/
theorem weightEquiv_weylAlternant (x : Fin 1 → ℤ) :
    weightEquiv (D.weylAlternant x) = T (x 0) - T (-x 0) := by
  classical
  have := (isFiniteType D).finite_weylGroup
  let := Fintype.ofFinite D.weylGroup
  let s : D.weylGroup := ⟨D.simpleReflectionEquiv 0, D.simpleReflectionEquiv_mem 0⟩
  have hs : (1 : D.weylGroup) ≠ s := by
    intro h
    have e := congrArg (fun w : D.weylGroup => LinearEquiv.det w.val) h
    simp [s, D.det_simpleReflectionEquiv] at e
  rw [weylAlternant, finsum_eq_sum_of_fintype, Fintype.sum_eq_add 1 s hs]
  · simp only [s, Subgroup.coe_one, map_one, Units.val_one,
      D.simpleReflectionEquiv_apply, reflection, D.det_simpleReflectionEquiv, Units.val_neg,
      AddMonoidAlgebra.single_neg, ← sub_eq_add_neg, map_sub, weightEquiv,
      AddMonoidAlgebra.mapDomainRingEquiv_single]
    rfl
  · intro w hw
    rcases weylGroup_cases D w with h | h
    · exact (hw.1 (Subtype.ext h)).elim
    · exact (hw.2 (Subtype.ext h)).elim

/-- In rank one the quotient of alternants is the ordinary string character. -/
theorem weightEquiv_weylCharacter (n : ℕ) :
    weightEquiv (D.weylCharacter (fun _ => (n : ℤ))) = LieTheory.RankOne.string n := by
  apply mul_left_cancel₀
    (weightEquiv.map_ne_zero_iff.mpr (isFiniteType D).weylAlternant_rho_ne_zero)
  rw [← map_mul, (isFiniteType D).weylAlternant_rho_mul_weylCharacter,
    weightEquiv_weylAlternant, weightEquiv_weylAlternant, mul_comm]
  exact (LieTheory.RankOne.numerator n).symm

theorem characterEquiv_weylCharacter (n : ℕ) :
    (characterEquiv D ⟨D.weylCharacter (fun _ => (n : ℤ)),
      (isFiniteType D).weylCharacter_mem _⟩).val = LieTheory.RankOne.string n :=
  weightEquiv_weylCharacter D n

/-- The signed string multiplicities in the integral Laurent expansion are
the dominant coefficients used by the general Weyl character basis. -/
theorem characterEquiv_expansion (a : D.weylInvariants) :
    ∃ b : ℕ →₀ ℤ, LieTheory.RankOne.expansion b = (characterEquiv D a).val ∧
      ∀ n, b n = D.weylMultiplicity (fun _ => (n : ℤ)) a.val := by
  obtain ⟨b, hb, _⟩ := (LieTheory.RankOne.character_ring (characterEquiv D a).val).mp
    (characterEquiv D a).property
  refine ⟨b, hb, fun n => ?_⟩
  rw [← LieTheory.RankOne.expansion_coeff b n, hb, characterEquiv_apply, mul_comm]
  change _ = (D.weylAlternant D.rho * a.val).coeff (fun _ => (n : ℤ) + 1)
  rw [← weightEquiv_coeff, map_mul, weightEquiv_weylAlternant]
  rfl

end CatLib.SlTwo.Generic
