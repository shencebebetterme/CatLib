/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-18 18:18:14 +08:00
-/
module

public import CatLib.HopfAlgebra.Exponent.Sweedler
public import Mathlib.RingTheory.HopfAlgebra.TensorProduct
public import Mathlib.RingTheory.Flat.Basic

/-! # Descent and specialization of Sweedler identities -/

@[expose] public section
noncomputable section
namespace CatLib.HopfExponent
open HopfAlgebra Coalgebra WithConv QuantumDouble
open scoped TensorProduct RingTheory.LinearMap
set_option backward.isDefEq.respectTransparency false

variable (R A : Type*) [CommRing R] [Ring A] [Bialgebra R A]
    (K : Type*) [CommRing K] [Algebra R K]

def ordinary (n : ℕ) : A →ₗ[R] A := (toConv (LinearMap.id : A →ₗ[R] A) ^ n).ofConv

def Period (n : ℕ) : Prop := ordinary R A n = ordinary R A 0

theorem extend_repr {x : A} {ι : Type*} (r : Coalgebra.Repr R x ι) :
    ∑ i ∈ r.index, (1 ⊗ₜ[R] r.left i : K ⊗[R] A) ⊗ₜ[K] (1 ⊗ₜ[R] r.right i : K ⊗[R] A) =
      comul (R := K) (1 ⊗ₜ[R] x : K ⊗[R] A) := by
  rw [TensorProduct.comul_tmul, Bialgebra.comul_one, ← r.eq, TensorProduct.tmul_sum, map_sum]
  exact Finset.sum_congr rfl fun _ _ => rfl

def extendRepr {x : A} {ι : Type*} (r : Coalgebra.Repr R x ι) :
    Coalgebra.Repr K (1 ⊗ₜ[R] x : K ⊗[R] A) ι :=
  ⟨r.index, fun i => 1 ⊗ₜ[R] r.left i, fun i => 1 ⊗ₜ[R] r.right i, extend_repr R A K r⟩

theorem ordinary_extend (n : ℕ) (x : A) :
    ordinary K (K ⊗[R] A) n (1 ⊗ₜ[R] x) = 1 ⊗ₜ[R] (ordinary R A n x) := by
  unfold ordinary
  induction n generalizing x with
  | zero =>
    rw [pow_zero, pow_zero, LinearMap.convOne_apply, LinearMap.convOne_apply,
      TensorProduct.counit_tmul, Bialgebra.counit_one, Algebra.algebraMap_eq_smul_one,
      Algebra.algebraMap_eq_smul_one (A := A), Algebra.TensorProduct.one_def]
    simp [TensorProduct.tmul_smul, TensorProduct.smul_tmul']
  | succ n ih =>
    let r := ℛ R x
    rw [pow_succ, pow_succ, (extendRepr R A K r).convMul_apply, r.convMul_apply,
      TensorProduct.tmul_sum]
    exact Finset.sum_congr rfl fun i _ => by
      simp [extendRepr, ih, Algebra.TensorProduct.tmul_mul_tmul]

theorem period_extend {n : ℕ} (h : Period R A n) : Period K (K ⊗[R] A) n := by
  unfold Period at *
  ext x
  change ordinary K (K ⊗[R] A) n (1 ⊗ₜ[R] x) = ordinary K (K ⊗[R] A) 0 (1 ⊗ₜ[R] x)
  rw [ordinary_extend, ordinary_extend, h]

theorem period_descend [Module.Flat R A] [FaithfulSMul R K] {n : ℕ}
    (h : Period K (K ⊗[R] A) n) : Period R A n := by
  unfold Period at *
  apply LinearMap.ext
  intro x
  apply Module.Flat.tensorProduct_mk_injective R A K
  rw [TensorProduct.mk_apply, TensorProduct.mk_apply, ← ordinary_extend, ← ordinary_extend, h]

variable {R A}

theorem ordinary_map {B : Type*} [Ring B] [Bialgebra R B] (f : A →ₐc[R] B) (n : ℕ) (x : A) :
    ordinary R B n (f x) = f (ordinary R A n x) := by
  let pre := f.toCoalgHom.convPrecomp (A := B)
  let post := f.toAlgHom.convPostcomp (C := A)
  have e : pre (toConv LinearMap.id ^ n) = post (toConv LinearMap.id ^ n) := by
    rw [map_pow, map_pow]; rfl
  exact congrArg (fun g => g.ofConv x) e

theorem period_transport {B : Type*} [Ring B] [Bialgebra R B] (f : A ≃ₐc[R] B) {n : ℕ}
    (h : Period R A n) : Period R B n := by
  unfold Period at *
  apply LinearMap.ext
  intro x
  obtain ⟨a,rfl⟩ := (show Function.Surjective f.toBialgHom from f.surjective) x
  rw [ordinary_map, ordinary_map, h]

theorem period_iff_sweedler (k H : Type*) [Field k] [Ring H] [HopfAlgebra k H] (n : ℕ) :
    Period k H n ↔ sweedlerExponent k H ∣ n := by
  rw [sweedlerExponent, orderOf_dvd_iff_pow_eq_one, ← WithConv.ofConv_injective.eq_iff]
  unfold Period ordinary
  rw [pow_zero]

universe u
variable (k H : Type u) [Field k] [Ring H] [HopfAlgebra k H] [FiniteDimensional k H]

theorem period_iff (h : antipode k (A := H) ^ 2 = 1) (n : ℕ) :
    Period k H n ↔ exponent k H ∣ n := by
  have inv : Function.Involutive (antipode k (A := H)) := fun x => DFunLike.congr_fun h x
  rw [period_iff_sweedler, exponent_eq_sweedler_of_involutive k H inv]

end CatLib.HopfExponent
