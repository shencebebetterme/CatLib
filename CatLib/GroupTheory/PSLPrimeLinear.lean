/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-12 21:39:35 +08:00
-/
module

public import Mathlib.LinearAlgebra.Determinant
public import Mathlib.FieldTheory.Finite.Basic
public import Mathlib.GroupTheory.Sylow

/-! # Shears and dilations over a finite field

The affine group of E acts linearly on E ⊕ F via homogeneous coordinates.
Extra coordinates are fixed. The two types of shear have determinant one.
Dilations by a p-subgroup also have determinant one when p does not
divide the order of the units of F.
-/

@[expose] public section
noncomputable section
namespace CatLib.PSLPrime

open Module

variable {F E : Type*} [Field F] [Field E] [Algebra F E]

/-- Coordinates for the affine action with r unused coordinates. -/
abbrev Space (F E : Type*) (r : ℕ) := E × F × (Fin r → F)

variable (F) (r : ℕ)

/-- Translate the E coordinate by a multiple of the homogeneous coordinate. -/
def upper (a : E) : End F (Space F E r) where
  toFun x := (x.1 + x.2.1 • a, x.2)
  map_add' x y := by simp [add_smul]; abel
  map_smul' c x := by simp [smul_add, mul_smul]

variable {F}

/-- The lower shear adds the value of a linear form to the homogeneous coordinate. -/
def lower (l : E →ₗ[F] F) : End F (Space F E r) where
  toFun x := (x.1, x.2.1 + l x.1, x.2.2)
  map_add' x y := by simp; abel
  map_smul' c x := by simp [mul_add]

variable (F)

/-- Dilation by a nonzero element of E on the first summand. -/
def dilation (E : Type*) [Field E] [Algebra F E] : Eˣ →* End F (Space F E r) where
  toFun t := {
    toFun x := ((t : E) * x.1, x.2)
    map_add' x y := by simp [mul_add]
    map_smul' c x := by simp }
  map_one' := by apply LinearMap.ext; intro x; simp
  map_mul' s t := by apply LinearMap.ext; intro x; simp [mul_assoc]

theorem upper_zero : upper F r (0 : E) = 1 := by
  apply LinearMap.ext
  intro x
  simp [upper]

theorem upper_add (a b : E) : upper F r (a+b) = upper F r a * upper F r b := by
  apply LinearMap.ext
  intro x
  simp [upper, smul_add]
  abel

theorem lower_zero : lower r (0 : E →ₗ[F] F) = 1 := by
  apply LinearMap.ext
  intro x
  simp [lower]

variable {F}

theorem lower_add (l m : E →ₗ[F] F) : lower r (l+m) = lower r l * lower r m := by
  apply LinearMap.ext
  intro x
  simp [lower]
  abel

variable (F)

theorem scale (t : Eˣ) (a : E) :
    dilation F r E t * upper F r a = upper F r (t * a) * dilation F r E t := by
  apply LinearMap.ext
  intro x
  simp [upper, dilation, mul_add]

variable {F}

/-- The first commutator is the rank-one shear x ↦ x + l(x) a on E.
Its commutator with translation by b recovers translation by a. -/
theorem shear_identity {a b : E} {l : E →ₗ[F] F} (ha : l a = 0) (hb : l b = 1) :
    let C := upper F r a * lower r l * upper F r (-a) * lower r (-l)
    C * upper F r b = upper F r a * upper F r b * C := by
  dsimp only
  apply LinearMap.ext
  intro x
  simp [upper, lower, ha, hb, add_smul]
  abel

variable (F)

/-- An additive family in the endomorphism monoid has trivial determinant. -/
theorem det_additive [Finite F] {V W : Type*} [AddCommGroup V] [Module F V]
    [AddCommGroup W] [Module F W]
    (U : V → End F W) (zero : U 0 = 1) (add : ∀ a b, U (a+b) = U a * U b) (a : V) :
    LinearMap.det (U a) = 1 := by
  let := Fintype.ofFinite F
  have pow (n : ℕ) : U a ^ n = U (n • a) := by
    induction n with
    | zero => simp [zero]
    | succ n ih => rw [pow_succ, ih, succ_nsmul, add]
  rw [← FiniteField.pow_card (LinearMap.det (U a)), ← map_pow, pow,
    ← Nat.cast_smul_eq_nsmul F, FiniteField.cast_card_eq_zero, zero_smul, zero, map_one]

/-- A dilation of p-power order has determinant one when p ∤ q−1. -/
theorem det_dilation [Finite F] {p : ℕ} (hp : p.Prime) (cop : ¬ p ∣ Nat.card F - 1)
    (T : Sylow p Eˣ) (t : T) : LinearMap.det (dilation F r E t) = 1 := by
  obtain ⟨m,eq⟩ := T.2 t
  let u := (LinearMap.det.comp (dilation F r E)).toHomUnits t
  have pm : u ^ (p^m) = 1 := by
    apply Units.ext
    change LinearMap.det (dilation F r E t) ^ (p^m) = (1 : F)
    rw [← map_pow, ← map_pow]
    exact (congrArg (LinearMap.det.comp (dilation F r E)) (congrArg T.1.subtype eq)).trans
      (map_one _)
  have d : orderOf u ∣ Nat.card F - 1 := by
    rw [← Nat.card_units F]
    exact orderOf_dvd_natCard u
  have h := Nat.eq_one_of_dvd_coprimes ((hp.coprime_iff_not_dvd.mpr cop).pow_left m)
    (orderOf_dvd_of_pow_eq_one pm) d
  exact congrArg Units.val (orderOf_eq_one_iff.mp h)

end CatLib.PSLPrime
