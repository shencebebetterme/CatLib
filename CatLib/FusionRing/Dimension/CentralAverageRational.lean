/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-12 03:35:40 +08:00
-/
module

public import CatLib.FusionRing.ComplexBasedRing
public import Mathlib.RingTheory.Flat.Localization
public import Mathlib.RingTheory.Localization.FractionRing
public import Mathlib.RingTheory.Noetherian.Basic
public import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

/-! # Rational surjectivity of central averaging

The integral Casimir has zero annihilator. Pairing a vector in its kernel
with its dual writes zero as a sum of squares, forcing each coordinate to
vanish. In a finite-rank based ring this gives surjectivity on the rational
center without any splitting-field hypothesis.
-/

@[expose] public section
noncomputable section
namespace CatLib.BasedRingData
open Module TensorProduct
open scoped TensorProduct Classical
variable {I A : Type*} [Ring A] [Fintype I] (B : BasedRingData I A)

/-- The integral trace pairs a vector with its dual by the sum of squares of
its coefficients in the distinguished basis. -/
theorem tau_mul_anti_self (x : A) :
    B.tau (x * (B.anti x).unop) = ∑ i, (B.basis.repr x i)^2 := by
  let T := (MulOpposite.opAddEquiv.symm.toAddMonoidHom.comp B.anti.toAddMonoidHom).toIntLinearMap
  have onBasis (i : I) : T (B.basis i) = B.basis (B.dual i) := B.anti_basis i
  change B.tau (x * T x) = _
  calc
    _ = B.tau (x * T (∑ i, B.basis.repr x i • B.basis i)) := by rw [B.basis.sum_repr]
    _ = _ := by
      simp only [map_sum,map_smul,onBasis,Finset.mul_sum,mul_smul_comm,B.tau_mul_dual]
      simp [pow_two]

/-- Right multiplication by the integral Casimir is injective. This also
applies when the identity is a sum of several basis elements. -/
theorem mul_centralAverage_one_injective :
    Function.Injective fun x : A => x * B.centralAverage 1 := by
  suffices kills : ∀ x : A, x * B.centralAverage 1 = 0 → x = 0 by
    intro x y h
    exact sub_eq_zero.mp (kills (x-y) (by rw [sub_mul,sub_eq_zero]; exact h))
  intro x hx
  have mass : ∑ i : I, ∑ j : I, (B.basis.repr (x * B.basis i) j)^2 = 0 := by
    simp_rw [← B.tau_mul_anti_self,map_mul,MulOpposite.unop_mul,B.anti_basis]
    simp only [← map_sum, ← mul_assoc]
    have eq : ∑ i, (x * B.basis i * B.basis (B.dual i)) * (B.anti x).unop =
        (x * B.centralAverage 1) * (B.anti x).unop := by
      simp [centralAverage,Finset.mul_sum,Finset.sum_mul,mul_assoc]
    rw [eq,hx,zero_mul,map_zero]
  have all (i : I) : x * B.basis i = 0 := by
    have hi := (Finset.sum_eq_zero_iff_of_nonneg
      (fun i _ => Finset.sum_nonneg fun j _ => sq_nonneg (B.basis.repr (x * B.basis i) j))).mp mass i (Finset.mem_univ _)
    apply B.basis.repr.injective
    ext j
    have hz := (Finset.sum_eq_zero_iff_of_nonneg (fun j _ => sq_nonneg (B.basis.repr (x * B.basis i) j))).mp hi j (Finset.mem_univ _)
    simpa using eq_zero_of_pow_eq_zero hz
  calc
    x = x * (∑ i, B.basis.repr 1 i • B.basis i) := by rw [B.basis.sum_repr,mul_one]
    _ = 0 := by simp only [Finset.mul_sum,mul_smul_comm,all,smul_zero,Finset.sum_const_zero]

/-- A map onto the integral averages is onto the center after extending
scalars to ℚ. The codomain is the rationalization of the actual center. -/
theorem rational_center_surjective {R : Type*} [Ring R] (F : R →+* Subring.center A)
    (h : ∀ x : A, ∃ y : R, (F y : A) = B.centralAverage x) :
    Function.Surjective (F.toAddMonoidHom.toIntLinearMap.baseChange ℚ) := by
  let Z := Subring.center A
  let m := LinearMap.mulRight ℤ (⟨B.centralAverage 1,B.centralAverage_mem_center 1⟩ : Z)
  have inj : Function.Injective m := by
    intro x y eq
    exact Subtype.ext (B.mul_centralAverage_one_injective (congrArg Subtype.val eq))
  let : Module.Finite ℤ A := Module.Finite.of_basis B.basis
  let : Module.Finite ℤ Z := Module.Finite.of_injective Z.subtype.toAddMonoidHom.toIntLinearMap Subtype.val_injective
  let : Module.Flat ℤ ℚ := IsLocalization.flat ℚ (nonZeroDivisors ℤ)
  have inj' : Function.Injective (m.baseChange ℚ) := Module.Flat.lTensor_preserves_injective_linearMap m inj
  intro z
  obtain ⟨v,rfl⟩ := (LinearMap.injective_iff_surjective (f := m.baseChange ℚ)).mp inj' z
  induction v using TensorProduct.inductionOn with
  | add p q hp hq =>
    obtain ⟨x,hx⟩ := hp
    obtain ⟨y,hy⟩ := hq
    exact ⟨x+y,by rw [map_add,map_add,hx,hy]⟩
  | tmul q x =>
    obtain ⟨y,hy⟩ := h x
    refine ⟨q ⊗ₜ[ℤ] y,?_⟩
    simp only [LinearMap.baseChange_tmul]
    congr 1
    apply Subtype.ext
    change (F y : A) = (x : A) * B.centralAverage 1
    rw [hy]
    simp only [centralAverage,mul_one,Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => by
      rw [(Subring.mem_center_iff.mp x.property (B.basis i)),mul_assoc]

end CatLib.BasedRingData
