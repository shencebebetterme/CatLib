/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-13 19:53:30 +08:00
-/
module

public import CatLib.Modular.AffineCharacters
public import CatLib.Modular.AlternatingFourier


/-! # The normalized alternating Fourier matrix on a level quotient -/

@[expose] public section
noncomputable section
namespace CatLib.AlternatingFourier

open Module Complex

variable {V : Type*} [AddCommGroup V] [Module ℝ V] (B : LinearMap.BilinForm ℝ V)
  (hs : B.IsSymm) (P : Submodule ℤ V) (κ : ℝ)

/-- The exponential level pairing descends in both variables to the period quotient. -/
def levelBicharacter :
    (P ⧸ levelPeriods B P κ) →+ AddChar (P ⧸ levelPeriods B P κ) ℂ where
  toFun := Quotient.lift (levelPairingCharacter B hs P κ) <| by
    intro a b hab
    ext z
    induction z using Submodule.Quotient.induction_on with | _ z =>
      change exp ((B a z / κ : ℝ) * _) = exp ((B b z / κ : ℝ) * _)
      rw [hs.eq (a : V) (z : V), hs.eq (b : V) (z : V)]
      exact congrArg (levelPairingCharacter B hs P κ z) (Quotient.sound hab)
  map_zero' := by
    ext z
    induction z using Submodule.Quotient.induction_on with | _ z =>
      change exp ((B (0 : V) z / κ : ℝ) * _) = 1
      simp
  map_add' a b := by
    induction a using Submodule.Quotient.induction_on with | _ a =>
      induction b using Submodule.Quotient.induction_on with | _ b =>
        ext z
        induction z using Submodule.Quotient.induction_on with | _ z =>
          change exp ((B ((a : V) + b) z / κ : ℝ) * _) =
            exp ((B a z / κ : ℝ) * _) * exp ((B b z / κ : ℝ) * _)
          rw [map_add, LinearMap.add_apply, add_div, Complex.ofReal_add, add_mul, Complex.exp_add]

/-- Symmetry of the real bilinear form descends to the exponential pairing. -/
theorem levelBicharacter_symmetric (x y : P ⧸ levelPeriods B P κ) :
    levelBicharacter B hs P κ x y = levelBicharacter B hs P κ y x := by
  induction x using Submodule.Quotient.induction_on with | _ x =>
    induction y using Submodule.Quotient.induction_on with | _ y =>
      change exp ((B x y / κ : ℝ) * _) = exp ((B y x / κ : ℝ) * _)
      rw [hs.eq (x : V) (y : V)]

/-- For the lattice dual to a coroot basis, distinct points of the quotient
give distinct exponential characters. -/
theorem levelBicharacter_injective {ι : Type*} [Finite ι] (b : Basis ι ℝ V)
    (hn : B.Nondegenerate) (hP : P = B.dualSubmodule (Submodule.span ℤ (Set.range b))) :
    Function.Injective (levelBicharacter B hs P κ) := by
  intro x y
  induction x using Submodule.Quotient.induction_on with | _ x =>
    induction y using Submodule.Quotient.induction_on with | _ y =>
      intro h
      have e : weightExponential B κ x = weightExponential B κ y :=
        MonoidHom.ext fun a => DFunLike.congr_fun h (Submodule.Quotient.mk a.toAdd)
      apply (Submodule.Quotient.eq _).mpr
      change κ⁻¹ • ((x : V) - y) ∈ B.dualSubmodule P
      have mem := (weightExponential_eq_iff B hs κ b hn hP x y).mp e
      have hdual : B.dualSubmodule P = Submodule.span ℤ (Set.range b) := by
        rw [hP, B.dualSubmodule_dualSubmodule_of_basis hn hs b]
      simpa only [hdual] using mem

/-- An isometric action on weights descends canonically to the quotient by periods. -/
@[instance_reducible] def levelAction {W : Type*} [Group W] [MulAction W P]
    (isometry : ∀ (w : W) (x y : P), B (w • x : P) (w • y : P) = B x y) :
    MulAction W (P ⧸ levelPeriods B P κ) where
  smul w := Quotient.map (fun x : P => w • x) <| by
    intro a b hab
    apply Quotient.exact
    apply (Submodule.Quotient.eq _).mpr
    have hab' := (Submodule.Quotient.eq (levelPeriods B P κ)).mp (Quotient.sound hab)
    intro y hy
    let z : P := ⟨y, hy⟩
    have hz := hab' (w⁻¹ • z : P) (w⁻¹ • z : P).property
    change B (κ⁻¹ • ((w • a : P) - (w • b : P) : V)) y ∈ (1 : Submodule ℤ ℝ)
    change B (κ⁻¹ • ((a : V) - b)) (w⁻¹ • z : P) ∈ (1 : Submodule ℤ ℝ) at hz
    simp only [map_smul, LinearMap.smul_apply, map_sub, LinearMap.sub_apply] at *
    have move (v : P) : B (w • v : P) y = B v (w⁻¹ • z : P) := by
      simpa only [smul_inv_smul] using isometry w v (w⁻¹ • z)
    rwa [move, move]
  one_smul x := by
    induction x using Submodule.Quotient.induction_on with | _ x =>
      exact congrArg Submodule.Quotient.mk (one_smul _ x)
  mul_smul w v x := by
    induction x using Submodule.Quotient.induction_on with | _ x =>
      exact congrArg Submodule.Quotient.mk (mul_smul w v x)

/-- Isometries preserving the weight lattice act by symmetries of the quotient pairing. -/
theorem levelBicharacter_invariant {W : Type*} [Group W] [MulAction W P]
    [MulAction W (P ⧸ levelPeriods B P κ)]
    (action_mk : ∀ (w : W) (x : P),
      w • (Submodule.Quotient.mk x : P ⧸ levelPeriods B P κ) = Submodule.Quotient.mk (w • x))
    (isometry : ∀ (w : W) (x y : P), B (w • x : P) (w • y : P) = B x y)
    (w : W) (x y : P ⧸ levelPeriods B P κ) :
    levelBicharacter B hs P κ (w • x) (w • y) = levelBicharacter B hs P κ x y := by
  induction x using Submodule.Quotient.induction_on with | _ x =>
    induction y using Submodule.Quotient.induction_on with | _ y =>
      rw [action_mk, action_mk]
      change exp ((B (w • x : P) (w • y : P) / κ : ℝ) * _) = exp ((B x y / κ : ℝ) * _)
      rw [isometry]

/-- The normalization for the positive-exponent kernel with `m` positive roots. -/
def weylScale (A : Type*) [Fintype A] (m : ℕ) : ℂ :=
  (-Complex.I) ^ m / (Real.sqrt (Fintype.card A) : ℝ)

/-- The common phase cancels the determinant of the opposition element. -/
theorem weylScale_phase (A : Type*) [Fintype A] [Nonempty A] (m : ℕ) :
    weylScale A m ^ 2 * (Fintype.card A : ℂ) * (-1) ^ m = 1 := by
  have hs : ((Real.sqrt (Fintype.card A) : ℝ) : ℂ) ^ 2 = (Fintype.card A : ℂ) := by
    exact_mod_cast Real.sq_sqrt (Nat.cast_nonneg (Fintype.card A) : (0 : ℝ) ≤ _)
  have hi : ((-I) ^ m) ^ 2 = ((-1 : ℂ) ^ m) := by
    rw [← pow_mul, Nat.mul_comm, pow_mul]
    simp
  have nz : (Fintype.card A : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  rw [weylScale, div_pow, hi, hs, div_mul_cancel₀ _ nz, ← mul_pow]
  simp

/-- The squared absolute value of the Weyl scalar is the reciprocal of the quotient order. -/
theorem weylScale_norm (A : Type*) [Fintype A] [Nonempty A] (m : ℕ) :
    weylScale A m * star (weylScale A m) * (Fintype.card A : ℂ) = 1 := by
  rw [show weylScale A m * star (weylScale A m) = (Complex.normSq (weylScale A m) : ℂ) from
    Complex.mul_conj _]
  rw [weylScale, Complex.normSq_div, map_pow, Complex.normSq_neg, Complex.normSq_I,
    one_pow, Complex.normSq_ofReal, Real.mul_self_sqrt (Nat.cast_nonneg _)]
  simp [Fintype.card_ne_zero]

/-- For the actual exponential on the level quotient of the weight lattice, the
open-orbit Weyl sum is invertible and squares to charge conjugation as soon as
the alcove and its opposition element have been identified. -/
theorem levelNormalizedMatrix {ι W J T : Type*} [Finite ι] [Group W] [Fintype W]
    [MulAction W P] [MulAction W (P ⧸ levelPeriods B P κ)] [Fintype J] [Fintype T]
    [DecidableEq J] [Fintype (P ⧸ levelPeriods B P κ)]
    (b : Basis ι ℝ V) (hn : B.Nondegenerate)
    (hP : P = B.dualSubmodule (Submodule.span ℤ (Set.range b)))
    (action_mk : ∀ (w : W) (x : P),
      w • (Submodule.Quotient.mk x : P ⧸ levelPeriods B P κ) = Submodule.Quotient.mk (w • x))
    (isometry : ∀ (w : W) (x y : P), B (w • x : P) (w • y : P) = B x y)
    (ε : W →* ℂ) (rep : J → (P ⧸ levelPeriods B P κ))
    (chart : (J × W) ⊕ T ≃ (P ⧸ levelPeriods B P κ))
    (regular : ∀ j w, chart (.inl (j,w)) = w • rep j)
    (singular : ∀ t, ∃ w : W, w • chart (.inr t) = chart (.inr t) ∧ ε w = -1)
    (dual : Equiv.Perm J) (longest : W) (opposition : ∀ k, longest • rep (dual k) = -rep k)
    (m : ℕ) (parity : ε longest = (-1) ^ m) :
    let S := normalizedMatrix (levelBicharacter B hs P κ) ε rep
      (weylScale (P ⧸ levelPeriods B P κ) m)
    S ^ 2 = Equiv.Perm.permMatrix ℂ dual⁻¹ ∧ IsUnit S := by
  classical
  have phase := weylScale_phase (P ⧸ levelPeriods B P κ) m
  rw [← parity] at phase
  have sqr := normalizedMatrix_square (levelBicharacter B hs P κ) ε rep chart
    regular singular (levelBicharacter_invariant B hs P κ action_mk isometry)
    (levelBicharacter_injective B hs P κ b hn hP) (levelBicharacter_symmetric B hs P κ)
    dual longest opposition _ phase
  refine ⟨sqr, (isUnit_pow_iff (by decide : 2 ≠ 0)).mp ?_⟩
  rw [sqr]
  exact (Group.isUnit dual).map (Matrix.permMatrixHom : Equiv.Perm J →* Matrix J J ℂ)

end CatLib.AlternatingFourier
