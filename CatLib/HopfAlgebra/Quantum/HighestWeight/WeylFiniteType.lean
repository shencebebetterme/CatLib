/-
Copyright 2026 Anthropic PBC. Apache-2.0.
Selected declarations adapted for CatLib from quantum-topology 4934c65, Lean 4.35.
-/
module

public import CatLib.HopfAlgebra.Quantum.Cartan.WeylQuotient
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.NormNum.Basic
public import CatLib.HopfAlgebra.Quantum.HighestWeight.Weyl
public import CatLib.HopfAlgebra.Quantum.RationalParameter
public import CatLib.HopfAlgebra.Quantum.HighestWeight.DrinfeldJimbo

@[expose] public section
namespace CatLib

/-
Weyl groups, alternants and characters of the Cartan data of finite type, without hypotheses.
-/

/-!
# Weyl alternants and Weyl characters in finite type

The lemmas of `CatLib.HopfAlgebra.Quantum.Cartan.WeylFacts` work under the hypothesis `WeylLowers` on a
Cartan datum `C`: the elements of the Weyl group lower the dominant weights.  For a datum of
finite type this hypothesis is read off from the weights of the simple modules of the quantum
group at a parameter that is not a root of unity (`Datum.weylLowers`); taking
the indeterminate of the rational function field over `ℚ` as parameter removes it:

* `CartanDatum.IsFiniteType.weylLowers`, `CartanDatum.IsFiniteType.finite_weylGroup`: the
  lowering property holds and the Weyl group is finite;
* `CartanDatum.IsFiniteType.weylAlternant_rho_ne_zero`: the alternant `A_ρ` is not zero;
* `CartanDatum.IsFiniteType.coeff_weylCharacter`: the coefficients of the Weyl character `χ_x`
  of a dominant weight are the weight multiplicities of the simple module of highest weight `x`
  (through `coeff_character`), and the coefficient at `x` is `1`;
* `CartanDatum.IsFiniteType.exists_weylGroup_apply_nonneg`: every weight is conjugate to a
  dominant weight under the Weyl group;
* `CartanDatum.IsFiniteType.weylAlternant_rho_mul_weylCharacter`: Weyl's formula
  `A_ρ * χ_x = A_(x + ρ)` for *every* weight `x`, dominant or not, so that in finite type the
  Weyl character is a quotient of alternants at every weight.
-/

namespace QuantumGroup

section CharacterCoeff

variable {I : Type*} {Λ : Type*} [AddCommGroup Λ] {k : Type*} [Field k] {P : Datum k I}
  {R : LatticeDatum P Λ} {V : Type*} [AddCommGroup V] [Module k V] [Module (R.AlgebraOf) V]
  [IsScalarTower k (R.AlgebraOf) V]

/-- If `P.q` is not a root of unity, the coefficient of the formal character of a
finite-dimensional module at a weight is the dimension of the weight space. -/
theorem coeff_character [FiniteDimensional k V] (hq : ∀ n : ℕ, n ≠ 0 → P.q ^ n ≠ 1)
    (wt : Λ →+ ℤ) :
    (character R V).coeff wt = Module.finrank k (weightSpace R V wt) := by
  classical
  have h1 : {wt : Λ →+ ℤ | weightSpace R V wt ≠ ⊥}.Finite :=
    WellFoundedGT.finite_ne_bot_of_iSupIndep (iSupIndep_weightSpace hq)
  have hsub : (Function.support fun wt : Λ →+ ℤ =>
      AddMonoidAlgebra.single wt (Module.finrank k (weightSpace R V wt) : ℤ)) ⊆
      ↑h1.toFinset := by
    intro wt' hwt'
    rw [Finset.mem_coe, Set.Finite.mem_toFinset, Set.mem_ofPred_eq]
    intro hb
    apply hwt'
    show AddMonoidAlgebra.single wt' _ = 0
    rw [hb, finrank_bot, Nat.cast_zero, AddMonoidAlgebra.single_zero]
  rw [character, finsum_eq_sum_of_support_subset _ hsub, AddMonoidAlgebra.coeff_sum,
    Finsupp.finsetSum_apply]
  simp only [AddMonoidAlgebra.coeff_single, Finsupp.single_apply]
  rw [Finset.sum_ite_eq']
  split_ifs with h
  · rfl
  · rw [Set.Finite.mem_toFinset, Set.mem_ofPred_eq, not_not] at h
    rw [h, finrank_bot, Nat.cast_zero]

end CharacterCoeff

namespace CartanDatum

variable {I : Type*} [Fintype I] {C : CartanDatum I}

/-- The elements of the Weyl group of a Cartan datum of finite type lower the dominant weights:
`w x = x - ∑ ν_i α_i` with all `ν_i ≥ 0`, for every dominant weight `x` and every `w`. -/
theorem IsFiniteType.weylLowers (hC : C.IsFiniteType) : C.WeylLowers := by
  classical
  exact (Datum.rationalFunction C ℚ).weylLowers hC
    (Datum.generic_powers (D := Datum.rationalFunction C ℚ) (not_isOfFinOrder_X ℚ))

/-- The Weyl group of a Cartan datum of finite type is finite. -/
theorem IsFiniteType.finite_weylGroup (hC : C.IsFiniteType) : Finite C.weylGroup :=
  CartanDatum.finite_weylGroup hC hC.weylLowers

/-- The Weyl alternant of `ρ` of a Cartan datum of finite type is not zero. -/
theorem IsFiniteType.weylAlternant_rho_ne_zero (hC : C.IsFiniteType) :
    C.weylAlternant C.rho ≠ 0 :=
  weylAlternant_ne_zero hC hC.weylLowers fun _ => Int.one_pos

/-- For a Cartan datum of finite type and `P.q` not a root of unity, the coefficients of the Weyl
character of a dominant weight `x` are the dimensions of the weight spaces of the simple module
of highest weight `x` of the quantum group. -/
theorem IsFiniteType.coeff_weylCharacter [DecidableEq I] {k : Type*} [Field k] {P : Datum k I}
    (hC : P.IsFiniteType) (hq : ∀ n : ℕ, n ≠ 0 → P.q ^ n ≠ 1) {x : I → ℤ} (hx : (0 ≤ x))
    (z : I → ℤ) :
    (P.weylCharacter x).coeff z = Module.finrank k (weightSpace P.rootLattice
      (SimpleModule P.rootLattice (P.weight x)) (P.weight z)) := by
  have hfd := finiteDimensional_simpleModule hC hq hx
  have h := congrArg (fun a : AddMonoidAlgebra ℤ ((I →₀ ℤ) →+ ℤ) => a.coeff (P.weight z))
    (character_simpleModule hC hq hx)
  rw [coeff_character hq] at h
  rw [h]
  exact (Finsupp.mapDomain_apply_of_injective P.weight_injective _ _).symm

private theorem coeff_self_generic {k : Type*} [Field k] (P : Datum k I)
    (hC : P.IsFiniteType) (hq : ¬ IsOfFinOrder P.q) {x : I → ℤ}
    (hx : 0 ≤ x) : (P.weylCharacter x).coeff x = 1 := by
  classical
  rw [IsFiniteType.coeff_weylCharacter (P := P) hC (P.generic_powers hq) hx,
    finrank_weightSpace_simpleModule_self hC (P.generic_powers hq) x]
  rfl

/-- The Weyl character of a dominant weight `x` of a Cartan datum of finite type has
coefficient `1` at `x`. -/
theorem IsFiniteType.coeff_weylCharacter_self (hC : C.IsFiniteType) {x : I → ℤ}
    (hx : (0 ≤ x)) : (C.weylCharacter x).coeff x = 1 :=
  coeff_self_generic (Datum.rationalFunction C ℚ) hC (not_isOfFinOrder_X ℚ) hx

/-- Weyl's formula for a dominant weight `x` of a Cartan datum of finite type:
`A_ρ * χ_x = A_(x + ρ)`. -/
theorem IsFiniteType.weylAlternant_rho_mul_weylCharacter_of_isDominant (hC : C.IsFiniteType)
    {x : I → ℤ} (hx : (0 ≤ x)) :
    C.weylAlternant C.rho * C.weylCharacter x = C.weylAlternant (x + C.rho) := by
  have h1 := hC.coeff_weylCharacter_self hx
  by_cases h : C.weylAlternant C.rho ≠ 0 ∧
      ∃ χ, C.weylAlternant C.rho * χ = C.weylAlternant (x + C.rho)
  · rw [weylCharacter, dite_eq_left h]
    exact h.2.choose_spec
  · rw [weylCharacter, dite_eq_right h] at h1
    simp at h1

/-- Every weight of a Cartan datum of finite type is moved to a dominant weight by an element
of the Weyl group. -/
theorem IsFiniteType.exists_weylGroup_apply_nonneg (hC : C.IsFiniteType) (y : I → ℤ) :
    ∃ w ∈ C.weylGroup, ∀ i, 0 ≤ w y i := by
  classical
  have := hC.finite_weylGroup
  obtain ⟨N, hN, hw⟩ := hC.exists_form_toWeight_eq
  obtain ⟨v, hv⟩ := hw fun _ => 1
  obtain ⟨w₀, hmax⟩ := Finite.exists_max fun w : C.weylGroup =>
    N * C.form v ((w : (I → ℤ) ≃ₗ[ℤ] (I → ℤ)) y)
  refine ⟨w₀, w₀.2, fun i => ?_⟩
  have h1 := hmax (⟨C.simpleReflectionEquiv i, C.simpleReflectionEquiv_mem i⟩ * w₀)
  simp only [Subgroup.coe_mul, LinearEquiv.mul_apply, simpleReflectionEquiv_apply] at h1
  have h2 : C.form v (C.simpleRoot i) = N := by
    rw [← C.toWeight_single i, C.form_toWeight_comm, hv]
    simp [Pi.single_apply]
  rw [simpleReflection, form_sub_right, form_smul_right, h2] at h1
  have hN2 : 0 < N * N := mul_self_pos.mpr hN
  nlinarith

/-- For a Cartan datum of finite type the alternant of `x + ρ` is a multiple of the alternant of
`ρ` for every weight `x`, dominant or not. -/
theorem IsFiniteType.exists_weylAlternant_rho_mul_eq (hC : C.IsFiniteType) (x : I → ℤ) :
    ∃ χ, C.weylAlternant C.rho * χ = C.weylAlternant (x + C.rho) := by
  obtain ⟨w, hw, hdom⟩ := hC.exists_weylGroup_apply_nonneg (x + C.rho)
  have halt : C.weylAlternant (x + C.rho) =
      ((LinearEquiv.det w : ℤˣ) : ℤ) • C.weylAlternant (w (x + C.rho)) := by
    rw [C.weylAlternant_apply_of_mem hw, smul_smul]
    rcases Int.units_eq_one_or (LinearEquiv.det w) with h | h <;> simp [h]
  by_cases hz : ∃ i, w (x + C.rho) i = 0
  · obtain ⟨i, hi⟩ := hz
    exact ⟨0, by rw [mul_zero, halt, C.weylAlternant_eq_zero_of_apply_eq_zero hi, smul_zero]⟩
  · have hdom' : 0 ≤ (w (x + C.rho) - C.rho) := fun i => by
      have h1 := hdom i
      change 0 ≤ w (x + C.rho) i at h1
      have h2 := (not_exists.mp hz) i
      simp only [Pi.zero_apply, Pi.sub_apply, rho]
      omega
    have h1 := hC.weylAlternant_rho_mul_weylCharacter_of_isDominant hdom'
    rw [sub_add_cancel] at h1
    exact ⟨((LinearEquiv.det w : ℤˣ) : ℤ) • C.weylCharacter (w (x + C.rho) - C.rho), by
      rw [mul_smul_comm, h1, halt]⟩

/-- Weyl's formula for every weight `x` of a Cartan datum of finite type:
`A_ρ * χ_x = A_(x + ρ)`, with `A_ρ ≠ 0`.  So in finite type the Weyl character is a quotient of
alternants at every weight. -/
theorem IsFiniteType.weylAlternant_rho_mul_weylCharacter (hC : C.IsFiniteType) (x : I → ℤ) :
    C.weylAlternant C.rho * C.weylCharacter x = C.weylAlternant (x + C.rho) := by
  have h : C.weylAlternant C.rho ≠ 0 ∧
      ∃ χ, C.weylAlternant C.rho * χ = C.weylAlternant (x + C.rho) :=
    ⟨hC.weylAlternant_rho_ne_zero, hC.exists_weylAlternant_rho_mul_eq x⟩
  rw [weylCharacter, dite_eq_left h]
  exact h.2.choose_spec

end CartanDatum

end QuantumGroup
