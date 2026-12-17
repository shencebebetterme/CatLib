/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-12 17:12:04 +08:00
-/
module

public import CatLib.HopfAlgebra.Lifting.Pentagon
public import CatLib.HopfAlgebra.Lifting.Separability

/-! # Correcting the first-order coassociativity obstruction

Inner derivations of the diagonal are commutators with tensors. Under
this identification, the linearized coassociativity equation and its
pentagon relation become the co-Hochschild differentials of degrees
two and three. Contracting the latter yields a correction which is a
derivation, preserving multiplicativity to the same order.
-/

@[expose] public section
noncomputable section
namespace CatLib.HopfLifting
open Module Coalgebra
open scoped TensorProduct
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000

section
variable {k H B : Type*} [Field k] [Ring H] [HopfAlgebra k H] [Ring B] [Algebra k B]

/-- An inner derivation at a given map. -/
def innerAt (u : B) (ρ : H →ₗ[k] B) : H →ₗ[k] B :=
  (LinearMap.mulLeft k u - LinearMap.mulRight k u) ∘ₗ ρ

theorem innerAt_apply (u : B) (ρ : H →ₗ[k] B) (x : H) :
    innerAt u ρ x = u * ρ x - ρ x * u := rfl

theorem innerAt_rTensor (u : B) (ρ : H →ₗ[k] B) (z : H ⊗[k] H) :
    (innerAt u ρ).rTensor H z =
      (u ⊗ₜ[k] 1) * ρ.rTensor H z - ρ.rTensor H z * (u ⊗ₜ[k] 1) := by
  induction z using TensorProduct.inductionOn with
  | add x y hx hy => simp only [map_add, mul_add, add_mul,hx,hy]; abel
  | tmul a b => simp [innerAt_apply, Algebra.TensorProduct.tmul_mul_tmul, TensorProduct.sub_tmul]

theorem innerAt_lTensor (u : B) (ρ : H →ₗ[k] B) (z : H ⊗[k] H) :
    (innerAt u ρ).lTensor H z =
      (1 ⊗ₜ[k] u) * ρ.lTensor H z - ρ.lTensor H z * (1 ⊗ₜ[k] u) := by
  induction z using TensorProduct.inductionOn with
  | add x y hx hy => simp only [map_add, mul_add, add_mul,hx,hy]; abel
  | tmul a b => simp [innerAt_apply, Algebra.TensorProduct.tmul_mul_tmul, TensorProduct.tmul_sub]

end

section
variable {R A : Type*} [CommRing R] [Ring A] [Algebra R A]
local notation "A₂" => A ⊗[R] A
local notation "A₃" => (A₂) ⊗[R] A

/-- First variation of the coassociativity defect. -/
def variation (d v : A →ₗ[R] A₂) (x : A) : A₃ :=
  d.rTensor A (v x) + v.rTensor A (d x) - splitLast d (v x) - splitLast v (d x)

end

variable {k H : Type*} [Field k] [Ring H] [HopfAlgebra k H]
local notation "H₂" => H ⊗[k] H
local notation "H₃" => (H₂) ⊗[k] H
local notation "Δ" => comul (R := k) (A := H)
local notation "δ" => Bialgebra.comulAlgHom k H
local notation "D₃" => diagonal (Bialgebra.comulAlgHom k H)
local notation "D₄" => diagonal (diagonal (Bialgebra.comulAlgHom k H))

theorem splitLast_diag (x : H) : splitLast (Δ) ((Δ) x) = (D₃) x :=
  coassoc_symm_apply x

private theorem splitLast_inner (v : H₂) (x : H) :
    splitLast (innerAt v (Δ)) ((Δ) x) =
      prepend k H v * (D₃) x - (D₃) x * prepend k H v := by
  rw [← splitLast_diag, splitLast, LinearMap.comp_apply, innerAt_lTensor]
  let f := (Algebra.TensorProduct.assoc k k k H H H).symm
  exact (map_sub f _ _).trans (congrArg₂ (· - ·) (map_mul f _ _) (map_mul f _ _))

theorem splitLast_mul {B : Type*} [Ring B] [Algebra k B] (x y : B ⊗[k] H) :
    splitLast (Δ) (x * y) = splitLast (Δ) x * splitLast (Δ) y :=
  map_mul ((Algebra.TensorProduct.assoc k k k B H H).symm.toAlgHom.comp
    (Algebra.TensorProduct.map (AlgHom.id k B) (δ))) x y

theorem rTensor_comul_mul (x y : H₂) :
    (Δ).rTensor H (x * y) = (Δ).rTensor H x * (Δ).rTensor H y :=
  map_mul (Algebra.TensorProduct.map (δ) (AlgHom.id k H)) x y

theorem variation_inner (v : H₂) (x : H) :
    variation (Δ) (innerAt v (Δ)) x =
      (D₃) x * dTwo (Δ) v - dTwo (Δ) v * (D₃) x := by
  rw [variation, splitLast_inner, innerAt_rTensor, innerAt_apply, map_sub, map_sub,
    splitLast_mul, splitLast_mul, rTensor_comul_mul, rTensor_comul_mul, splitLast_diag]
  simp only [dTwo, LinearMap.add_apply, LinearMap.sub_apply, LinearMap.flip_apply,
    TensorProduct.mk_apply, add_mul, mul_add, sub_mul, mul_sub]
  rw [show (Δ).rTensor H ((Δ) x) = (D₃) x from rfl]
  abel

private theorem split_middle (x : H) :
    (splitLast (B := H) (Δ)).rTensor H ((D₃) x) = (D₄) x := by
  change (splitLast (B := H) (Δ)).rTensor H ((Δ).rTensor H ((Δ) x)) =
    (D₃).toLinearMap.rTensor H ((Δ) x)
  generalize (Δ) x = z
  induction z using TensorProduct.inductionOn with
  | add x y hx hy => simp only [map_add, hx, hy]
  | tmul a b => simp [splitLast_diag]

private theorem split_fourth (x : H) :
    splitLast (Δ) ((D₃) x) = (D₄) x := by
  change splitLast (Δ) ((Δ).rTensor H ((Δ) x)) = _
  rw [← split_disjoint, splitLast_diag]
  change ((Δ).rTensor H).rTensor H ((Δ).rTensor H ((Δ) x)) = (D₃).toLinearMap.rTensor H ((Δ) x)
  generalize (Δ) x = z
  induction z using TensorProduct.inductionOn with
  | add x y hx hy => simp only [map_add, hx, hy]
  | tmul a b => simp only [LinearMap.rTensor_tmul]; rfl

private theorem split_first (x : H) :
    ((Δ).rTensor H).rTensor H ((D₃) x) = (D₄) x := by
  rw [← split_fourth]
  conv_lhs => rw [← splitLast_diag]
  exact split_disjoint _ _

private theorem insert_diag (x : H) :
    insertThree (D₃).toLinearMap ((Δ) x) = (D₄) x := by
  rw [← split_middle, ← splitLast_diag]
  generalize (Δ) x = z
  induction z using TensorProduct.inductionOn with
  | add x y hx hy => simp only [map_add, hx, hy]
  | tmul a b =>
    simp only [insertThree, LinearMap.comp_apply, LinearMap.lTensor_tmul, AlgHom.toLinearMap_apply]
    rw [show (D₃) b = (Δ).rTensor H ((Δ) b) from rfl]
    simp only [splitLast, LinearMap.comp_apply, LinearMap.lTensor_tmul, LinearEquiv.coe_coe]
    generalize (Δ) b = t
    induction t using TensorProduct.inductionOn with
    | add x y hx hy => simp only [map_add, TensorProduct.tmul_add, hx, hy]
    | tmul c d => simp

private theorem insert_inner (u : H₃) (x : H) :
    insertThree (innerAt u (D₃).toLinearMap) ((Δ) x) =
      (prepend k H).rTensor H u * (D₄) x - (D₄) x * (prepend k H).rTensor H u := by
  let f := (Algebra.TensorProduct.map (Algebra.TensorProduct.assoc k k k H H H).symm.toAlgHom
    (AlgHom.id k H)).comp (Algebra.TensorProduct.assoc k k k H (H₂) H).symm.toAlgHom
  have e : (prepend k H).rTensor H u = f (1 ⊗ₜ[k] u) := by
    induction u using TensorProduct.inductionOn with
    | add a b ha hb => simp only [map_add, TensorProduct.tmul_add, ha, hb]
    | tmul a b => rw [LinearMap.rTensor_tmul]; rfl
  rw [e, ← insert_diag, insertThree, LinearMap.comp_apply, LinearMap.comp_apply, innerAt_lTensor]
  exact (map_sub f _ _).trans (congrArg₂ (· - ·) (map_mul f _ _) (map_mul f _ _))

private theorem split_first_mul (x y : H₃) :
    ((Δ).rTensor H).rTensor H (x * y) =
      ((Δ).rTensor H).rTensor H x * ((Δ).rTensor H).rTensor H y :=
  map_mul (Algebra.TensorProduct.map (Algebra.TensorProduct.map (δ) (AlgHom.id k H))
    (AlgHom.id k H)) x y

private theorem split_middle_mul (x y : H₃) :
    (splitLast (B := H) (Δ)).rTensor H (x * y) =
      (splitLast (B := H) (Δ)).rTensor H x * (splitLast (B := H) (Δ)).rTensor H y :=
  map_mul (Algebra.TensorProduct.map
    ((Algebra.TensorProduct.assoc k k k H H H).symm.toAlgHom.comp
      (Algebra.TensorProduct.map (AlgHom.id k H) (δ))) (AlgHom.id k H)) x y

private theorem commutator_sum {A : Type*} [Ring A] (a b c d e x : A) :
    a*x-x*a - (b*x-x*b) + (c*x-x*c) - (d*x-x*d) + (e*x-x*e) =
      (a-b+c-d+e)*x-x*(a-b+c-d+e) := by
  simp only [add_mul, sub_mul, mul_add, mul_sub]
  abel

theorem pentagon_inner (u : H₃) (x : H) :
    pentagon (Δ) (innerAt u (D₃).toLinearMap) x =
      dThree (Δ) u * (D₄) x - (D₄) x * dThree (Δ) u := by
  rw [pentagon, insert_inner, innerAt_rTensor, innerAt_apply, AlgHom.toLinearMap_apply]
  simp only [map_sub, split_first_mul, split_middle_mul, splitLast_mul,
    split_first, split_middle, split_fourth]
  rw [show (D₃).toLinearMap.rTensor H ((Δ) x) = (D₄) x from rfl]
  exact commutator_sum ((prepend k H).rTensor H u) (((Δ).rTensor H).rTensor H u)
    ((splitLast (B := H) (Δ)).rTensor H u) (splitLast (Δ) u) (u ⊗ₜ[k] 1) ((D₄) x)

/-- A first-order coassociativity obstruction satisfying the derivation
and pentagon identities can be removed by a first-order derivation. -/
theorem correct_obstruction [FiniteDimensional k H] [IsSemisimpleRing H]
    (co : IsCosemisimpleCoalgebra k H) (F : H →ₗ[k] H₃)
    (der : ∀ x y, F (x * y) = (D₃) x * F y + F x * (D₃) y)
    (pent : ∀ x, pentagon (Δ) F x = 0) :
    ∃ v : H →ₗ[k] H₂, (∀ x y, v (x * y) = (Δ) x * v y + v x * (Δ) y) ∧
      ∀ x, F x + variation (Δ) v x = 0 := by
  obtain ⟨u, hu⟩ := derivation_inner (D₃) F der
  have e : F = innerAt u (D₃).toLinearMap := LinearMap.ext hu
  subst F
  obtain ⟨v, hv⟩ := obstruction_boundary co u fun x =>
    sub_eq_zero.mp ((pentagon_inner u x).symm.trans (pent x))
  refine ⟨innerAt v (Δ), fun x y => ?_, fun x => ?_⟩
  · rw [innerAt_apply, innerAt_apply, innerAt_apply,
      show (Δ) (x * y) = (Δ) x * (Δ) y from map_mul (δ) x y]
    simp only [mul_sub, sub_mul, mul_assoc]
    abel
  · rw [variation_inner, innerAt_apply, AlgHom.toLinearMap_apply,
      show u * (D₃) x = (D₃) x * u + (dTwo (Δ) v * (D₃) x - (D₃) x * dTwo (Δ) v) by
        have h := (hv x).eq
        rw [sub_mul, mul_sub] at h
        rw [← sub_add_cancel (u * (D₃) x) (dTwo (Δ) v * (D₃) x), h]
        abel]
    abel

end CatLib.HopfLifting
