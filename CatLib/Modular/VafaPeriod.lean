/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-12 03:15:32 +08:00
-/
module

public import CatLib.Modular.VafaWeights
public import Mathlib.Algebra.TrivSqZeroExt.Basic
public import Mathlib.LinearAlgebra.TensorProduct.Tower
public import Mathlib.LinearAlgebra.FreeModule.PID

/-! # Twist periods over integral dimension rings -/

@[expose] public section
noncomputable section
namespace CatLib.Vafa
open scoped TensorProduct
open TrivSqZeroExt
set_option backward.isDefEq.respectTransparency false

variable {n : ℕ} (N : FusionTable n) {G R : Type*} [CommGroup G] [CommRing R]
  (d : Fin n → R) (θ : Fin n → G)

/-- Use a character and its dual to annihilate each twist by the
square of the formal codegree times the character value. -/
theorem character_twist_tmul (b : Fin n → R)
    (sym : ∀ i j p, N i j p = N j i p)
    (dim : ∀ i j, (∑ r, d r * (N i j r : R)) = d i * d j)
    (dual : ∀ j r, (∑ i, b i * (N i j r : R)) = d j * b r)
    (vafa : Equations N θ) (m : Fin n) :
    (((∑ i, b i * d i) ^ 2 * d m) ⊗ₜ[ℤ] Additive.ofMul (θ m)) = 0 := by
  let M := R ⊗[ℤ] Additive G
  let S := TrivSqZeroExt R M
  let j := algebraMap R S
  let t : Additive G →+ S := (inrHom R M).toAddMonoidHom.comp
    ((TensorProduct.mk ℤ R (Additive G)) (1 : R)).toAddMonoidHom
  have rows (i j m r : Fin n) := congrArg (fun x => t (Additive.ofMul x)) (vafa i j m r)
  simp only [ofMul_pow, ofMul_prod, ofMul_mul, map_add, map_nsmul, map_sum, nsmul_eq_mul] at rows
  have eq := character_weighted_vafa (R := S) (fun i j p => (N i j p : S)) (fun i => j (d i)) (fun i => j (b i))
    (fun i => t (Additive.ofMul (θ i))) (fun i j p => congrArg Nat.cast (sym i j p))
    (fun i h => by simpa only [map_sum, map_mul, map_natCast] using congrArg j (dim i h))
    (fun h r => by simpa only [map_sum, map_mul, map_natCast] using congrArg j (dual h r))
    (fun i j m r => by simpa only [channel, Nat.cast_sum, Nat.cast_mul, Nat.cast_add] using rows i j m r) m
  have lift : j ((∑ i, b i * d i)^2 * d m) = (∑ i, j (b i) * j (d i))^2 * j (d m) := by simp
  rw [← lift] at eq
  change inl _ * inr (1 ⊗ₜ[ℤ] Additive.ofMul (θ m)) = (0 : S) at eq
  have e := congrArg TrivSqZeroExt.snd eq
  rw [inl_mul_inr, snd_inr, snd_zero, TensorProduct.smul_tmul', smul_eq_mul, mul_one, Algebra.algebraMap_self_apply] at e
  exact e

/-- The order of each twist divides `D² dᵢ` in any dimension ring which
is finite free as an abelian group. The equation itself holds before any
freeness assumption. -/
theorem weighted_twist_tmul
    (sym : ∀ i j p, N i j p = N j i p)
    (dim : ∀ i j, (∑ r, d r * (N i j r : R)) = d i * d j)
    (dual : ∀ j r, (∑ i, d i * (N i j r : R)) = d j * d r)
    (vafa : Equations N θ) (m : Fin n) :
    (((∑ i, d i ^ 2) ^ 2 * d m) ⊗ₜ[ℤ] Additive.ofMul (θ m)) = 0 := by
  simpa only [pow_two] using character_twist_tmul N d θ d sym dim dual vafa m

/-- A vanishing pure tensor with a group element means that its order
divides every integral coordinate of the other factor. -/
theorem order_dvd_of_tmul_eq_zero {A : Type*} [AddCommGroup A] [Module ℤ A] [Module.Free ℤ A]
    (a : A) (g : G) (eq : a ⊗ₜ[ℤ] Additive.ofMul g = 0) {ι : Type*} (b : Module.Basis ι ℤ A)
    (i : ι) : (orderOf g : ℤ) ∣ b.coord i a := by
  let l := (TensorProduct.lid ℤ (Additive G)).toLinearMap.comp ((b.coord i).rTensor _)
  have h := congrArg l eq
  change _ = l 0 at h
  rw [map_zero] at h
  change b.coord i a • Additive.ofMul g = 0 at h
  exact orderOf_dvd_iff_zpow_eq_one.mpr (congrArg Additive.toMul h)

/-- If one element of a finite free integral coefficient ring annihilates
all twists after tensoring, their common period divides that element. -/
theorem commonPeriod_dvd {I : Type*} [Fintype I] [Module.Finite ℤ R] [Module.Free ℤ R]
    (a : R) (t : I → G) (eq : ∀ i, a ⊗ₜ[ℤ] Additive.ofMul (t i) = 0) :
    ((Finset.univ.lcm fun i => orderOf (t i) : ℕ) : R) ∣ a := by
  classical
  let N := Finset.univ.lcm fun i => orderOf (t i)
  let b := Module.finBasis ℤ R
  have coords (j : Fin (Module.finrank ℤ R)) : (N : ℤ) ∣ b.coord j a := by
    rw [← Int.dvd_natAbs, Int.natCast_dvd_natCast]
    apply Finset.lcm_dvd
    intro i _
    rw [← Int.natCast_dvd_natCast, Int.dvd_natAbs]
    exact order_dvd_of_tmul_eq_zero a (t i) (eq i) b j
  choose c h using coords
  refine ⟨∑ j, c j • b j, ?_⟩
  change a = (N : R) * _
  rw [← nsmul_eq_mul, Finset.smul_sum, ← b.sum_repr a]
  apply Finset.sum_congr rfl
  intro j _
  change b.coord j a • b j = N • c j • b j
  rw [h, mul_smul, natCast_zsmul]

end CatLib.Vafa
