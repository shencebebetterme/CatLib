/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-14 16:53:28 +08:00
-/
module

public import CatLib.HopfAlgebra.Quantum.DividedPowerCoproduct
import Mathlib.RingTheory.Localization.BaseChange
import Mathlib.RingTheory.Flat.Domain
import Mathlib.RingTheory.Flat.TorsionFree
import Mathlib.RingTheory.Flat.Localization
import Mathlib.RingTheory.DedekindDomain.Dvr
import Mathlib.Algebra.MonoidAlgebra.MapDomain

/-! # Integer torsion in the integral tensor comparison

After rationalizing the coefficient ring one obtains `ℚ[v,v⁻¹]`, a
Dedekind domain. Over this ring torsion-free modules are flat. Thus
the kernel of the map from the integral tensor product into the generic
one consists of integer torsion, which disappears upon specialization
in characteristic zero.
-/

noncomputable section
namespace CatLib.QuantumGroup.Lusztig
open LaurentPolynomial TensorProduct
open scoped nonZeroDivisors
set_option backward.isDefEq.respectTransparency false

private abbrev RatCoeff := LaurentPolynomial ℚ
private abbrev denoms : Submonoid Coeff := ℤ⁰.map (Int.castRingHom Coeff)

private def rationalize : Coeff →+* RatCoeff :=
  AddMonoidAlgebra.mapRingHom ℤ (Int.castRingHom ℚ)

local instance : Algebra Coeff RatCoeff := rationalize.toAlgebra

private theorem rat_monomial (m : ℤ) (a : ℤ) :
    algebraMap Coeff RatCoeff (C a * T m) = C (a : ℚ) * T m := by
  rw [← single_eq_C_mul_T, ← single_eq_C_mul_T]
  exact AddMonoidAlgebra.mapRingHom_single (Int.castRingHom ℚ) _ _

local instance : IsLocalization denoms RatCoeff where
  map_units x := by
    obtain ⟨x,n,hn,rfl⟩ := x
    change IsUnit (algebraMap Coeff RatCoeff (n : Coeff))
    rw [map_intCast, ← map_intCast (C : ℚ →+* RatCoeff)]
    exact (isUnit_iff_ne_zero.mpr (Int.cast_ne_zero.mpr (nonZeroDivisors.ne_zero hn))).map _
  surj x := by
    induction x using LaurentPolynomial.induction_on' with
    | add x y hx hy =>
      obtain ⟨⟨a,b⟩,ha⟩ := hx
      obtain ⟨⟨c,d⟩,hc⟩ := hy
      refine ⟨⟨a*d.val + c*b.val,b*d⟩, ?_⟩
      dsimp only [Submonoid.coe_mul] at *
      rw [map_add, map_mul, map_mul, map_mul, ← ha, ← hc]
      ring
    | C_mul_T m a =>
      refine ⟨⟨C (a.num : ℤ) * T m, ⟨(a.den : Coeff), ?_⟩⟩, ?_⟩
      · refine ⟨a.den, mem_nonZeroDivisors_of_ne_zero (by exact_mod_cast a.den_ne_zero), ?_⟩
        simp
      · dsimp only
        rw [rat_monomial, map_natCast, ← map_natCast (C : ℚ →+* RatCoeff), mul_right_comm,
          ← map_mul, Rat.mul_den_eq_num]
  exists_of_eq := by
    intro f g h
    have e : f = g := AddMonoidAlgebra.map_injective (Int.castRingHom ℚ).toAddMonoidHom
      (Int.cast_injective (α := ℚ)) h
    exact ⟨1, by rw [e]⟩

local instance : IsDedekindDomain RatCoeff :=
  IsLocalization.isDedekindDomain (Polynomial ℚ)
    (powers_le_nonZeroDivisors_of_noZeroDivisors Polynomial.X_ne_zero) _

private theorem rational_map_zero {M V : Type*} [AddCommGroup M] [AddCommGroup V]
    [Module Coeff M] [Module Coeff V] [Module.IsTorsionFree Coeff M]
    (f : M →ₗ[Coeff] V) (hf : Function.Injective f) (x : M ⊗[Coeff] M)
    (h : TensorProduct.map f f x = 0) : ∃ n : ℤ, n ≠ 0 ∧ (n : Coeff) • x = 0 := by
  have : Module.Flat Coeff RatCoeff := IsLocalization.flat RatCoeff denoms
  have : Module.IsTorsionFree RatCoeff (RatCoeff ⊗[Coeff] M) :=
    IsLocalizedModule.isTorsionFree (TensorProduct.mk Coeff RatCoeff M 1) denoms
  have inj : Function.Injective (f.baseChange RatCoeff) :=
    Module.Flat.lTensor_preserves_injective_linearMap f hf
  let e := AlgebraTensorModule.distribBaseChange Coeff RatCoeff M M
  let e' := AlgebraTensorModule.distribBaseChange Coeff RatCoeff V V
  let g := TensorProduct.map (f.baseChange RatCoeff) (f.baseChange RatCoeff)
  have h0 : (1 : RatCoeff) ⊗ₜ[Coeff] x = 0 := by
    apply e.injective
    apply (show Function.Injective g from TensorProduct.map_injective_of_flat_flat_of_isDomain
      _ _ inj inj)
    rw [map_zero, map_zero]
    suffices g (e ((1 : RatCoeff) ⊗ₜ[Coeff] x)) =
        e' ((1 : RatCoeff) ⊗ₜ[Coeff] TensorProduct.map f f x) by rw [this,h]; simp
    clear h
    induction x using TensorProduct.inductionOn with
    | tmul a b => simp [g, e, e']
    | add a b ha hb => rw [tmul_add, map_add, map_add, ha, hb, map_add, tmul_add, map_add]
  obtain ⟨⟨_,n,hn,rfl⟩,he⟩ :=
    (IsLocalizedModule.eq_zero_iff denoms (TensorProduct.mk Coeff RatCoeff (M ⊗[Coeff] M) 1)
      (m := x)).mp h0
  exact ⟨n, nonZeroDivisors.ne_zero hn, he⟩

private theorem rational_map_eq {M V : Type*} [AddCommGroup M] [AddCommGroup V]
    [Module Coeff M] [Module Coeff V] [Module.IsTorsionFree Coeff M]
    (f : M →ₗ[Coeff] V) (hf : Function.Injective f) (x y : M ⊗[Coeff] M)
    (h : TensorProduct.map f f x = TensorProduct.map f f y) :
    ∃ n : ℤ, n ≠ 0 ∧ (n : Coeff) • x = (n : Coeff) • y := by
  obtain ⟨n,hn,he⟩ := rational_map_zero f hf (x-y) (by rw [map_sub, h, sub_self])
  rw [smul_sub, sub_eq_zero] at he
  exact ⟨n,hn,he⟩

variable {k ι : Type*} [Field k] (D : Datum k ι)

/-- The only possible ambiguity in an integral coproduct lift is integer torsion. -/
public theorem tensorMap_torsion (x y : integral D ⊗[Coeff] integral D)
    (h : tensorMap D x = tensorMap D y) :
    ∃ n : ℤ, n ≠ 0 ∧ (n : Coeff) • x = (n : Coeff) • y := by
  let f := (integral D).val.toLinearMap
  have hf : Function.Injective f := fun _ _ he => Subtype.ext he
  have : Module.IsTorsionFree Coeff (U (generic D)) :=
    Module.IsTorsionFree.trans_faithfulSMul Coeff Frac _
  have : Module.IsTorsionFree Coeff (integral D) :=
    hf.moduleIsTorsionFree f (map_smul f)
  refine rational_map_eq (M := integral D) (V := U (generic D)) f hf x y ?_
  let e := IsLocalization.moduleTensorEquiv Coeff⁰ Frac (U (generic D)) (U (generic D))
  have hm (z : integral D ⊗[Coeff] integral D) : TensorProduct.map f f z = e (tensorMap D z) := by
    induction z using TensorProduct.inductionOn with
    | tmul a b => rw [TensorProduct.map_tmul, tensorMap_tmul]; rfl
    | add a b ha hb => rw [map_add, ha, hb, map_add, map_add]
  rw [hm, hm, h]

end CatLib.QuantumGroup.Lusztig
