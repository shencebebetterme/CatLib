/-
Copyright 2026 Anthropic PBC. Apache-2.0.
Adapted for CatLib from quantum-topology 4934c65, FrobeniusSchur/Generalized/Proofs.lean.
-/
module

public import CatLib.FusionCategory.Indicators.SignedIndicator
public import CatLib.NumberTheory.CyclotomicIntegerNorm
public import Mathlib.NumberTheory.Cyclotomic.Gal

/-! # Cyclotomic integrality and Galois action for generalized indicators

Each result works at any common twist period. For degree zero, coprimality
forces the power to be a sign. The two actions are determined on the
cyclotomic field by the identity and complex conjugation.
-/

public section
namespace CatLib
open CategoryTheory MonoidalCategory FusionCenter IntermediateField
open scoped Classical ComplexConjugate IntermediateField
attribute [local instance] centerRigid
set_option backward.isDefEq.respectTransparency false

variable {C : Type*} [Category* C] [FusionCategory ℂ C] [Fintype (SimpleClass C)]
    [IsFusionCategory ℂ (Center C)] [Fintype (SimpleClass (Center C))]
    (p : PivotalStructure C) (hs : p.IsSpherical) (r : RibbonStructure (Center C))
    (ht : CenterTwistInducedBy p r.toBraidingTwist)
    {N : ℕ} [NeZero N] (period : ∀ i, twistScalar ℂ r i ^ N = 1)
    {ζ : ℂ} (root : IsPrimitiveRoot ζ N)
local notation "ν" => signedIndicator p r ht

include hs period root

/-- The cyclotomic field of a primitive root of the twist period contains
every generalized indicator. -/
theorem signedIndicator_mem_adjoin (Z : Center C) (V : C) (m l : ℤ) :
    ν Z V m l ∈ ℚ⟮ζ⟯ := by
  rw [← indicatorValueField_eq_adjoin_root root]
  exact signedIndicator_mem_twistField p r ht hs period Z V m l

/-- In fact all signed indicators lie in the ring of cyclotomic integers. -/
theorem signedIndicator_mem_cyclotomicRing (Z : Center C) (V : C) (m l : ℤ) :
    ν Z V m l ∈ Algebra.adjoin ℤ ({ζ} : Set ℂ) :=
  (mem_cyclotomicRing_iff_isIntegral root
    (signedIndicator_mem_adjoin p hs r ht period root Z V m l)).mpr
      (signedIndicator_isIntegral p r ht Z V m l)

/-- The action on a primitive root determines the winding action whenever
the residue is also coprime to the degree. -/
theorem signedIndicator_galois {a : ℤ} (unit : IsCoprime (N:ℤ) a)
    (σ : ℂ ≃ₐ[ℚ] ℂ) (power : σ ζ = ζ^a)
    (Z : Center C) (V : C) (m l : ℤ) (cop : IsCoprime m a) :
    σ (ν Z V m l) = ν Z V m (l * a) := by
  by_cases zero : m = 0
  · subst m
    have mem := signedIndicator_mem_adjoin p hs r ht period root Z V 0 l
    rcases Int.isUnit_iff.mp (isCoprime_zero_left.mp cop) with rfl | rfl
    · rw [zpow_one] at power
      rw [mul_one]
      exact algEquiv_eq_on_adjoin_simple (τ := (1 : ℂ ≃ₐ[ℚ] ℂ)) power mem
    · rw [zpow_neg_one, Complex.inv_eq_conj
        (Complex.norm_eq_one_of_pow_eq_one root.pow_eq_one (NeZero.ne N))] at power
      rw [mul_neg_one, ← signedIndicator_conj p r ht hs]
      exact algEquiv_eq_on_adjoin_simple (τ := Complex.conjAe.restrictScalars ℚ) power mem
  rw [signedIndicator_eq_sum p r ht Z, signedIndicator_eq_sum p r ht Z V m (l*a), map_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [map_mul, map_natCast]
  congr 1
  match m with
  | .ofNat 0 => exact (zero rfl).elim
  | .ofNat (m+1) => exact generalizedIndicator_galois p hs r ht period i V m l a cop unit root σ power
  | .negSucc m =>
    have c : IsCoprime ((m+1:ℕ):ℤ) a := (IsCoprime.neg_left_iff _ _).mp cop
    rw [signedIndicator, signedIndicator, ← neg_mul]
    exact generalizedIndicator_galois p hs r ht period i (Vᘁ : C) m (-l) a c unit root σ power

/-- A single automorphism of the finite cyclotomic field acts on all
admissible signed degrees, independently of the two objects. -/
theorem signedIndicator_cyclotomic_action (a : ℤ) (unit : IsCoprime a (N:ℤ)) :
    ∃ σ : ℚ⟮ζ⟯ ≃ₐ[ℚ] ℚ⟮ζ⟯, σ (AdjoinSimple.gen ℚ ζ) = AdjoinSimple.gen ℚ ζ ^ a ∧
      ∀ (Z : Center C) (V : C) (m l : ℤ), IsCoprime a m →
        ∃ x : ℚ⟮ζ⟯, (x : ℂ) = ν Z V m l ∧ (σ x : ℂ) = ν Z V m (a*l) := by
  let K := ℚ⟮ζ⟯
  let : IsCyclotomicExtension {N} ℚ K :=
    (IntermediateField.isCyclotomicExtension_singleton_iff_eq_adjoin N ℚ ℂ K root).mpr rfl
  let : IsGalois ℚ K := IsCyclotomicExtension.isGalois {N} ℚ K
  obtain ⟨τ,hτ⟩ := CyclotomicProjection.zpower_automorphism unit.symm
  have power := hτ ζ root.pow_eq_one
  let σ := τ.restrictNormal K
  have act (x : K) : (σ x : ℂ) = τ x := AlgEquiv.restrictNormal_commutes τ K x
  refine ⟨σ, ?_, fun Z V m l cop => ?_⟩
  · apply Subtype.ext
    rw [act]
    change τ ζ = K.val (AdjoinSimple.gen ℚ ζ ^ a)
    rw [map_zpow₀]
    exact power
  · refine ⟨⟨_,signedIndicator_mem_adjoin p hs r ht period root Z V m l⟩,rfl,?_⟩
    rw [act, mul_comm a]
    exact signedIndicator_galois p hs r ht period root unit.symm τ power Z V m l cop.symm

end CatLib
