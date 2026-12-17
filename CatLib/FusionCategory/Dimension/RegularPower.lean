/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-11 02:31:20 +08:00
-/
module

public import CatLib.FusionCategory.Dimension.ExponentPrimes
public import Mathlib.LinearAlgebra.Matrix.CharP

/-! # Frobenius powers of the spherical regular element

In a braided spherical category the dimension-weighted sum of the dual
fusion matrices is the rank-one matrix `d dᵀ`. In characteristic `q` its
`q`-th power is a sum of individual powers, giving a formula for the
vacuum multiplicities that appear in prime-order indicators.
-/

@[expose] public section
noncomputable section
namespace CatLib
open CategoryTheory MonoidalCategory FusionCenter
open scoped Classical
set_option backward.isDefEq.respectTransparency false

variable {q : ℕ}

/-- Frobenius is additive on a family of pairwise commuting elements of
an arbitrary semiring of characteristic `q`. -/
theorem sum_pow_prime_of_commute {I R : Type*} [Semiring R] [CharP R q]
    (hq : q.Prime) (s : Finset I) (x : I → R) (comm : ∀ i j, Commute (x i) (x j)) :
    (∑ i ∈ s, x i)^q = ∑ i ∈ s, x i ^ q := by
  induction s using Finset.induction_on with
  | empty => simp [zero_pow hq.ne_zero]
  | @insert i s hi ih =>
    have c := Commute.sum_right s x (x i) (fun j _ => comm i j)
    obtain ⟨z,h⟩ := c.exists_add_pow_prime_eq hq
    rw [Finset.sum_insert hi, Finset.sum_insert hi, h, ih, CharP.cast_eq_zero R q]
    simp

/-- The `n+1`-st power of the outer product `d dᵀ` is `(∑ dᵢ²)^n • (d dᵀ)`. -/
theorem outer_self_pow_succ {I R : Type*} [Fintype I] [CommRing R] (d : I → R) (n : ℕ) :
    Matrix.vecMulVec d d ^ (n+1) = (∑ i, d i ^ 2)^n • Matrix.vecMulVec d d := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ, ih, smul_mul_assoc, pow_succ, mul_smul]
    congr 1
    ext i j
    simp only [Matrix.mul_apply, Matrix.vecMulVec_apply, Matrix.smul_apply, smul_eq_mul,
      Finset.sum_mul]
    exact Finset.sum_congr rfl fun _ _ => by ring

variable {C : Type*} [Category* C] [FusionCategory ℂ C] [Fintype (SimpleClass C)]
local notation "I" => SimpleClass C

/-- Tensor powers act by powers of the fusion matrix, `N(X^n) = N(X)^n`. -/
theorem fusionMatrix_tensorPower (X : C) (n : ℕ) :
    fusionMatrix ℂ (tensorPowerObject X n) = fusionMatrix ℂ X ^ n := by
  induction n with
  | zero => rw [tensorPowerObject, fusionMatrix_unit, pow_zero]
  | succ n ih => rw [tensorPowerObject, fusionMatrix_tensor, ih, pow_succ']

/-- The vacuum coefficient of `N(X)^n` counts invariant tensors. -/
theorem fusionMatrix_pow_vacuum (X : C) (n : ℕ) :
    (fusionMatrix ℂ X ^ n) (fusionUnitClass ℂ) (fusionUnitClass ℂ) =
      Module.finrank ℂ (𝟙_ C ⟶ tensorPowerObject X n) := by
  rw [← fusionMatrix_tensorPower]
  exact (Linear.homCongr ℂ (fusionUnitClassRepIso ℂ)
    (whiskerLeftIso _ (fusionUnitClassRepIso ℂ) ≪≫ ρ_ _)).finrank_eq

variable [BraidedCategory C]

/-- The braiding gives commuting operators `N(X) N(Y) = N(Y) N(X)`. -/
theorem fusionMatrix_commute (X Y : C) : Commute (fusionMatrix ℂ X) (fusionMatrix ℂ Y) := by
  change _ * _ = _ * _
  rw [← fusionMatrix_tensor, ← fusionMatrix_tensor]
  ext i j
  exact (Linear.homCongr ℂ (Iso.refl _) (whiskerRightIso (β_ X Y) _)).finrank_eq

variable (p : PivotalStructure C) (hs : p.IsSpherical)
local notation "O" => integralClosure ℤ ℂ

/-- The dimension character with values in algebraic integers, `dᵢ = dim(Xᵢ)`. -/
def simpleDimensionInteger (i : I) : O :=
  ⟨pivotalDimension ℂ p i.rep, pivotalDimension_isIntegral ℂ p i.rep⟩

include hs in
/-- The regular matrix identity `∑ dᵢ N(Xᵢᘁ) = d dᵀ`, after any change of scalars. -/
theorem regular_dual_matrix {K : Type*} [CommRing K] (f : O →+* K) :
    let d i := f (simpleDimensionInteger p i)
    ∑ i : I, d i • (Nat.castRingHom K).mapMatrix (fusionMatrix ℂ (i.repᘁ : C)) =
      Matrix.vecMulVec d d := by
  intro d
  ext j l
  have h : ∑ i : I, simpleDimensionInteger p i * (fusionMatrix ℂ (i.repᘁ : C) j l : O) =
      simpleDimensionInteger p j * simpleDimensionInteger p l := by
    apply Subtype.ext
    simp [simpleDimensionInteger]
    have dual : pivotalDimension ℂ p (j.repᘁ : C) = pivotalDimension ℂ p j.rep :=
      congrArg (TensorCategory.unitEndEquiv (k := ℂ) (C := C)).symm (hs j.rep).symm
    rw [← dual, ← pivotalDimension_tensor, pivotalDimension_sum_simples]
    apply Finset.sum_congr rfl
    intro i _
    rw [mul_comm, fusionMatrix_rightDual, Matrix.transpose_apply]
    have eq := (Linear.homCongr ℂ (Iso.refl l.rep) (β_ i.rep j.rep)).finrank_eq
    have tr := congrArg (fun B : Matrix I I ℕ => B i l) (fusionMatrix_rightDual ℂ j.rep)
    exact congrArg (fun n : ℕ => (n : ℂ) * pivotalDimension ℂ p i.rep) (eq.trans tr.symm)
  simpa [Matrix.sum_apply, Matrix.vecMulVec_apply, d] using congrArg f h

variable {K : Type*} [CommRing K] [CharP K q]

include hs in
/-- In characteristic `q`, the weighted invariant multiplicities satisfy
`∑ dᵢ^q dim Hom(𝟙,(Xᵢᘁ)^q) = dim(C)^(q-1)`. -/
theorem regular_power_vacuum (f : O →+* K) (hq : q.Prime) :
    (∑ i : I, f (simpleDimensionInteger p i)^q *
      (Module.finrank ℂ (𝟙_ C ⟶ tensorPowerObject (i.repᘁ : C) q) : K)) =
      f (sphericalDimensionInteger p) ^ (q-1) := by
  let d (i : I) := f (simpleDimensionInteger p i)
  let N (i : I) := (Nat.castRingHom K).mapMatrix (fusionMatrix ℂ (i.repᘁ : C))
  let u := fusionUnitClass (C := C) ℂ
  have du : d u = 1 := by
    have e : simpleDimensionInteger p u = 1 := Subtype.ext
      ((congrArg _ (pivotalDimension_iso p (fusionUnitClassRepIso ℂ))).trans (pivotalDimension_unit p))
    exact (congrArg f e).trans (map_one f)
  have D : f (sphericalDimensionInteger p) = ∑ i, d i ^ 2 := by
    have h : sphericalDimensionInteger p = ∑ i : I, simpleDimensionInteger p i ^ 2 := by
      apply Subtype.ext
      simp [sphericalDimensionInteger, simpleDimensionInteger]
    simp [h, d]
  have c (i j : I) : Commute (d i • N i) (d j • N j) :=
    ((fusionMatrix_commute _ _).map (Nat.castRingHom K).mapMatrix).smul_left _ |>.smul_right _
  let : Nonempty I := ⟨u⟩
  have e := sum_pow_prime_of_commute hq Finset.univ _ c
  have h : ∑ i, d i • N i = Matrix.vecMulVec d d := regular_dual_matrix p hs f
  rw [h, show Matrix.vecMulVec d d ^ q = _ from
    (congrArg (Matrix.vecMulVec d d ^ ·) (Nat.sub_add_cancel hq.pos).symm).trans
      (outer_self_pow_succ d (q-1)), ← D] at e
  have a (i : I) : (N i ^ q) u u =
      (Module.finrank ℂ (𝟙_ C ⟶ tensorPowerObject (i.repᘁ : C) q) : K) := by
    unfold N
    rw [← map_pow]
    exact congrArg Nat.cast (fusionMatrix_pow_vacuum _ _)
  simpa only [Matrix.sum_apply, smul_pow, Matrix.smul_apply, smul_eq_mul,
    Matrix.vecMulVec_apply, du, mul_one, a] using congrArg (· u u) e.symm

end CatLib
