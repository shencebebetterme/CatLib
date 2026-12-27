/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-27 12:38:26 +08:00
-/
module

public import CatLib.FusionCategory.ModularExtension.Minimal.Classes

/-!
# The two families of minimal extensions of super vector spaces

The Ising label ζ is the braiding eigenvalue on the unit summand of
σ ⊗ σ. The invariant classifying marked extensions is the normalized
trace of this braiding. The vacuum entry of the Ising R-matrix exchanges
these two parameters by an involution. On the pointed side the invariant
is already the self-braiding of either odd simple.

The parameter comparison and classification statements adapt the
sixteen-fold way in quantum-topology 4934c65, Copyright 2026 Anthropic PBC,
Apache-2.0. The standard forms here include a marking of the fermion.
-/

@[expose] public section
noncomputable section
namespace CatLib.TensorCategory.MinimalExtension
open Sixteen

local notation "Ising" => {ζ : ℂ // ζ ^ 8 = -1}
local notation "Pointed" => {κ : ℂ // κ ^ 8 = 1}

/-- The sign in the Ising parametrization is fixed by the associator. -/
def isingSign (ζ : Ising) : ℂ := (Real.sqrt 2 : ℂ) * isingTau ζ

theorem isingSign_eq_or (ζ : Ising) : isingSign ζ = 1 ∨ isingSign ζ = -1 := by
  apply sq_eq_one_iff.mp
  rw [isingSign, mul_pow, ofReal_sqrt_two_sq, two_mul_isingTau_sq ζ.2]

theorem sq_add_inv_sq_eq (ζ : Ising) :
    (ζ : ℂ) ^ 2 + ((ζ : ℂ) ^ 2)⁻¹ = isingSign ζ * (Real.sqrt 2 : ℂ) := by
  have eq : ((ζ : ℂ) ^ 2)⁻¹ = -(ζ : ℂ) ^ 6 := by
    apply inv_eq_of_mul_eq_one_right
    rw [mul_neg, ← pow_add, show 2 + 6 = 8 by decide, ζ.2, neg_neg]
  rw [eq, isingSign, mul_right_comm, ← sq, ofReal_sqrt_two_sq, isingTau]
  ring

/-- The equation for ζ² + ζ⁻² determines the sign uniquely. -/
theorem eq_isingSign (ζ : Ising) {ε : ℂ}
    (h : (ζ : ℂ) ^ 2 + ((ζ : ℂ) ^ 2)⁻¹ = ε * (Real.sqrt 2 : ℂ)) : ε = isingSign ζ :=
  mul_right_cancel₀ ofReal_sqrt_two_ne_zero (h.symm.trans (sq_add_inv_sq_eq ζ))

/-- The change from a trace parameter to the eigenvalue on the unit. -/
theorem isingR_vacuum (ζ : Ising) :
    isingR ζ none none (some 1) = isingSign ζ * (ζ : ℂ)⁻¹ := by
  have nz : (ζ : ℂ) ≠ 0 := norm_pos_iff.mp ((norm_eq_one_of_pow_eight ζ.2).symm ▸ zero_lt_one)
  rw [isingR, ite_eq_left rfl, isingSign, isingTau, ← div_eq_mul_inv,
    div_eq_div_iff ofReal_sqrt_two_ne_zero nz, mul_right_comm (Real.sqrt 2 : ℂ),
    ← sq, ofReal_sqrt_two_sq]
  ring

/-- Exchange the two possible conventions for the Ising parameter. -/
def isingParameter (ζ : Ising) : Ising :=
  ⟨isingR ζ none none (some 1), by
    rw [isingR_vacuum, mul_pow, inv_pow, ζ.2]
    rcases isingSign_eq_or ζ with h | h <;> rw [h] <;> norm_num⟩

theorem isingParameter_involutive : Function.Involutive isingParameter := by
  intro ζ
  have e : isingSign (isingParameter ζ) = isingSign ζ := by
    apply Eq.symm
    apply eq_isingSign
    rw [← sq_add_inv_sq_eq]
    change isingR ζ none none (some 1) ^ 2 + (isingR ζ none none (some 1) ^ 2)⁻¹ = _
    rw [isingR_vacuum, mul_pow, sq_eq_one_iff.mpr (isingSign_eq_or ζ), one_mul, inv_pow,
      inv_inv, add_comm]
  apply Subtype.ext
  change isingR (isingParameter ζ) none none (some 1) = ζ
  rw [isingR_vacuum, e]
  change isingSign ζ * (isingR ζ none none (some 1))⁻¹ = ζ
  rw [isingR_vacuum]
  rcases isingSign_eq_or ζ with h | h <;> rw [h] <;> simp [inv_neg]

/-- In the Ising standard form indexed by ζ the two eigenvalues on σ ⊗ σ
are ζ on the unit and ζ⁻³ on the fermion. -/
theorem isingR_channels (ζ : Ising) :
    isingR (isingParameter ζ) none none (some 1) = ζ ∧
      isingR (isingParameter ζ) none none isingFermion = (ζ : ℂ) ^ (-3 : ℤ) := by
  have unit : isingR (isingParameter ζ) none none (some 1) = ζ :=
    congrArg Subtype.val (isingParameter_involutive ζ)
  refine ⟨unit, ?_⟩
  have nz : (ζ : ℂ) ≠ 0 := norm_pos_iff.mp ((norm_eq_one_of_pow_eight ζ.2).symm ▸ zero_lt_one)
  have fourth : (isingParameter ζ : ℂ) ^ 4 = ((ζ : ℂ) ^ 4)⁻¹ := by
    change isingR ζ none none (some 1) ^ 4 = _
    rw [isingR_vacuum, mul_pow, inv_pow]
    rcases isingSign_eq_or ζ with h | h <;> rw [h] <;> norm_num
  let x := (isingParameter ζ : ℂ)
  calc
    isingR x none none isingFermion = isingR x none none (some 1) * x ^ 4 := by
      simp only [isingR, ofAdd_one_ne_one, ite_false, ite_true,
        div_mul_eq_mul_div]
      congr 1
      have h : x ^ 8 = -1 := (isingParameter ζ).2
      linear_combination x * h
    _ = (ζ : ℂ) ^ (-3 : ℤ) := by
      dsimp only [x]
      rw [unit, fourth, ← div_eq_mul_inv, zpow_neg, zpow_ofNat]
      field_simp

/-- Self-braidings of the pointed standard forms, in the order
`0, u, v, u + v` with `u` the marked fermion. -/
theorem pointed_self_braidings (κ : Pointed) :
    ((κ : ℂ) ^ 4 = -1 →
      cyclicBraid κ 0 0 = 1 ∧ cyclicBraid κ 2 2 = -1 ∧
        cyclicBraid κ 1 1 = κ ∧ cyclicBraid κ 3 3 = κ) ∧
    ((κ : ℂ) ^ 4 = 1 →
      kleinBraid κ 0 0 = 1 ∧ kleinBraid κ (0, 1) (0, 1) = -1 ∧
        kleinBraid κ (1, 0) (1, 0) = κ ∧ kleinBraid κ (1, 1) (1, 1) = κ) := by
  constructor
  · intro h
    refine ⟨pow_zero _, cyclicBraid_two_two h, pow_one _, ?_⟩
    change (κ : ℂ) ^ 9 = κ
    rw [pow_succ, κ.2, one_mul]
  · intro _
    simp [kleinBraid]

/-- The braiding invariant in each of the two eight-element families. -/
def kindInvariant : Ising ⊕ Pointed → ℂ
  | .inl ζ => isingParameter ζ
  | .inr κ => κ

theorem kindInvariant_pow_sixteen (s : Ising ⊕ Pointed) : kindInvariant s ^ 16 = 1 := by
  rw [show 16 = 8 * 2 by decide, pow_mul]
  cases s with
  | inl ζ => rw [kindInvariant, (isingParameter ζ).2, neg_one_sq]
  | inr κ => rw [kindInvariant, κ.2, one_pow]

theorem injective_kindInvariant : Function.Injective kindInvariant := by
  have separate (ζ : Ising) (κ : Pointed) : kindInvariant (.inl ζ) ≠ kindInvariant (.inr κ) := by
    intro e
    have h := (isingParameter ζ).2
    rw [show (isingParameter ζ : ℂ) = κ from e, κ.2] at h
    norm_num at h
  rintro (ζ | κ) (ζ' | κ') h
  · exact congrArg Sum.inl (isingParameter_involutive.injective (Subtype.ext h))
  · exact (separate ζ κ' h).elim
  · exact (separate ζ' κ h.symm).elim
  · exact congrArg Sum.inr (Subtype.ext h)

theorem exists_kindInvariant_eq {ξ : ℂ} (h : ξ ^ 16 = 1) :
    ∃ s, kindInvariant s = ξ := by
  rw [show 16 = 8 * 2 by decide, pow_mul, sq_eq_one_iff] at h
  rcases h with h | h
  · exact ⟨.inr ⟨ξ, h⟩, rfl⟩
  · exact ⟨.inl (isingParameter ⟨ξ, h⟩), congrArg Subtype.val (isingParameter_involutive ⟨ξ, h⟩)⟩

/-- Identify complex solutions of the power equation with roots of unity. -/
def rootEquiv (n : ℕ) [NeZero n] : {x : ℂ // x ^ n = 1} ≃ rootsOfUnity n ℂ :=
  (Equiv.subtypeEquivRight fun _ => (Polynomial.mem_nthRoots (NeZero.pos n)).symm).trans
    (rootsOfUnityEquivNthRoots ℂ n).symm

/-- Label the marked equivalence classes by their Ising or pointed parameters. -/
def kindEquiv : Ising ⊕ Pointed ≃ MinimalMext (SVec ℂ) :=
  let f : Ising ⊕ Pointed → {ξ : ℂ // ξ ^ 16 = 1} :=
    fun s => ⟨kindInvariant s, kindInvariant_pow_sixteen s⟩
  let e := Equiv.ofBijective f
    ⟨fun _ _ h => injective_kindInvariant (congrArg Subtype.val h), fun ξ =>
      (exists_kindInvariant_eq ξ.2).imp fun _ h => Subtype.ext h⟩
  e.trans ((rootEquiv 16).trans classEquiv.symm)

/-- The class invariant of a named extension is its prescribed root. -/
@[simp] theorem classEquiv_kindEquiv (s : Ising ⊕ Pointed) :
    classEquiv (kindEquiv s) =
      rootsOfUnity.mkOfPowEq (kindInvariant s) (kindInvariant_pow_sixteen s) :=
  (classEquiv.apply_symm_apply
    (rootEquiv 16 ⟨kindInvariant s, kindInvariant_pow_sixteen s⟩)).trans (Subtype.ext (Units.ext rfl))

theorem mk_eq_kindEquiv_iff (s : Ising ⊕ Pointed) (E : MinimalExtension (SVec ℂ)) :
    E.cls = kindEquiv s ↔ IsInvariant E.ι (kindInvariant s) := by
  rw [← classEquiv.injective.eq_iff, classEquiv_kindEquiv]
  let ξ := rootsOfUnity.mkOfPowEq (kindInvariant s) (kindInvariant_pow_sixteen s)
  change E.invariantRoot = ξ ↔ IsInvariant E.ι ((ξ : ℂˣ) : ℂ)
  exact ⟨fun h => h ▸ E.isInvariant_invariantRoot, invariantRoot_eq⟩

/-- The left family has the Ising fusion rules and the specified F- and R-symbols. -/
theorem mk_eq_kindEquiv_inl_iff (ζ : Ising) (E : MinimalExtension (SVec ℂ)) :
    E.cls = kindEquiv (.inl ζ) ↔ IsIsingType (isingParameter ζ) E.ι := by
  rw [mk_eq_kindEquiv_iff, kindInvariant]
  refine ⟨fun h => ?_, IsIsingType.isInvariant (isingParameter ζ).2⟩
  rcases E.isMinimalExtension.hasType h with h | h | h
  · exact h.2
  · exact (pow_eight_ne_neg_one (.inl h.1) (isingParameter ζ).2).elim
  · exact (pow_eight_ne_neg_one (.inr h.1) (isingParameter ζ).2).elim

/-- The right family is cyclic for κ⁴ = -1 and Klein for κ⁴ = 1.
The standard forms mark the element of order two coming from the odd line. -/
theorem mk_eq_kindEquiv_inr_iff (κ : Pointed) (E : MinimalExtension (SVec ℂ)) :
    E.cls = kindEquiv (.inr κ) ↔
      ((κ : ℂ) ^ 4 = -1 ∧ IsCyclicType κ E.ι) ∨ ((κ : ℂ) ^ 4 = 1 ∧ IsKleinType κ E.ι) := by
  rw [mk_eq_kindEquiv_iff, kindInvariant]
  refine ⟨fun h => ?_, fun h => HasType.isInvariant (.inr h)⟩
  apply (E.isMinimalExtension.hasType h).resolve_left
  intro e
  have h8 := e.1
  rw [κ.2] at h8
  norm_num at h8

/-- Exactly eight of the sixteen labels lie on each side. -/
theorem card_kinds : Nat.card Ising = 8 ∧ Nat.card Pointed = 8 := by
  have hp := (Nat.card_congr (rootEquiv 8)).trans (Complex.card_rootsOfUnity 8)
  have n := (Nat.card_congr kindEquiv).trans card_minimalMext_sVec
  let : Finite (Ising ⊕ Pointed) := Finite.of_equiv _ (kindEquiv.trans classEquiv).symm
  let : Finite Ising := Finite.of_injective (Sum.inl : Ising → Ising ⊕ Pointed) Sum.inl_injective
  let : Finite Pointed := Finite.of_equiv _ (rootEquiv 8).symm
  rw [Nat.card_sum, hp] at n
  exact ⟨by omega, hp⟩

end CatLib.TensorCategory.MinimalExtension
