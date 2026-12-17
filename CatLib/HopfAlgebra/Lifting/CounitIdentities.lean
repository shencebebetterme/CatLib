/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-12 17:25:40 +08:00
-/
module

public import CatLib.HopfAlgebra.Lifting.Character

/-! # The two counit identities

Contracting one leg with the lifted character gives an algebra
endomorphism reducing to the identity. Composition with the character
preserves it by uniqueness. Coassociativity now makes the endomorphism
idempotent, so it is the identity.
-/

@[expose] public section
noncomputable section
namespace CatLib.HopfLifting
open Module Coalgebra
open scoped TensorProduct
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000

variable {R A : Type*} [CommRing R] [Ring A] [Algebra R A]
local notation "A₂" => A ⊗[R] A

/-- Apply a character to the first tensor factor. -/
def onLeft (e : A →ₐ[R] R) : A₂ →ₐ[R] A :=
  (Algebra.TensorProduct.lid R A).toAlgHom.comp (Algebra.TensorProduct.map e (AlgHom.id R A))

/-- Apply a character to the second tensor factor. -/
def onRight (e : A →ₐ[R] R) : A₂ →ₐ[R] A :=
  (Algebra.TensorProduct.rid R R A).toAlgHom.comp (Algebra.TensorProduct.map (AlgHom.id R A) e)

@[simp] theorem onLeft_tmul (e : A →ₐ[R] R) (x y : A) :
    onLeft e (x ⊗ₜ[R] y) = e x • y := rfl

@[simp] theorem onRight_tmul (e : A →ₐ[R] R) (x y : A) :
    onRight e (x ⊗ₜ[R] y) = e y • x := rfl

variable (e : A →ₐ[R] R) (d : A →ₐ[R] A ⊗[R] A)

theorem left_idem (hc : ∀ x, d.toLinearMap.rTensor A (d x) = splitLast d.toLinearMap (d x))
    (he : ∀ x, e (onLeft e (d x)) = e x) (x : A) :
    onLeft e (d (onLeft e (d x))) = onLeft e (d x) := by
  let E := (onLeft e).toLinearMap.rTensor A
  have left (z : A₂) : onLeft e (E (d.toLinearMap.rTensor A z)) = onLeft e z := by
    induction z using TensorProduct.inductionOn with
    | add a b ha hb => simp only [map_add,ha,hb]
    | tmul a b => simp [E,he]
  have right (z : A₂) : onLeft e (E (splitLast d.toLinearMap z)) =
      onLeft e (d (onLeft e z)) := by
    induction z using TensorProduct.inductionOn with
    | add a b ha hb => simp only [map_add,ha,hb]
    | tmul a b =>
      simp only [splitLast, LinearMap.comp_apply, LinearMap.lTensor_tmul,
        AlgHom.toLinearMap_apply, onLeft_tmul, map_smul]
      generalize d b = t
      induction t using TensorProduct.inductionOn with
      | add x y hx hy => simp only [TensorProduct.tmul_add, map_add, smul_add, hx, hy]
      | tmul x y =>
        simp [E,mul_smul]
  rw [← right, ← hc, left]

theorem right_idem (hc : ∀ x, d.toLinearMap.rTensor A (d x) = splitLast d.toLinearMap (d x))
    (he : ∀ x, e (onRight e (d x)) = e x) (x : A) :
    onRight e (d (onRight e (d x))) = onRight e (d x) := by
  let E := (TensorProduct.rid R (A₂)).toLinearMap ∘ₗ e.toLinearMap.lTensor (A₂)
  have eval (a : A₂) (b : A) : E (a ⊗ₜ[R] b) = e b • a := rfl
  have left (z : A₂) : onRight e (E (d.toLinearMap.rTensor A z)) =
      onRight e (d (onRight e z)) := by
    induction z using TensorProduct.inductionOn with
    | add a b ha hb => simp only [map_add,ha,hb]
    | tmul a b => simp [eval]
  have right (z : A₂) : onRight e (E (splitLast d.toLinearMap z)) = onRight e z := by
    induction z using TensorProduct.inductionOn with
    | add a b ha hb => simp only [map_add,ha,hb]
    | tmul a b =>
      rw [onRight_tmul, ← he b]
      simp only [splitLast,LinearMap.comp_apply,LinearMap.lTensor_tmul,AlgHom.toLinearMap_apply]
      generalize d b = t
      induction t using TensorProduct.inductionOn with
      | add x y hx hy => simp only [TensorProduct.tmul_add, map_add, add_smul, hx, hy]
      | tmul x y => simp [eval,smul_smul]
  rw [← left, hc, right]

variable {k H : Type*} [Field k] [Ring H] [HopfAlgebra k H] {π : R →+* k}
  {t : R} {r : Reduction π A H}
local notation "Δ" => comul (R := k) (A := H)
local notation "ε" => counit (R := k) (A := H)
local notation "ε₀" => Bialgebra.counitAlgHom k H

theorem reduce_left (he : ∀ x, π (e x) = (ε) (r.f x))
    (hd : ∀ x, (r.tensor r).f (d x) = (Δ) (r.f x)) (x : A) :
    r.f (onLeft e (d x)) = r.f x := by
  have red (z : A₂) : r.f (onLeft e z) = onLeft (ε₀) ((r.tensor r).f z) := by
    induction z using TensorProduct.inductionOn with
    | add a b ha hb => simp only [map_add,ha,hb]
    | tmul a b => rw [onLeft_tmul,map_smulₛₗ,he,Reduction.tensor_tmul,onLeft_tmul]; rfl
  rw [red,hd]
  change TensorProduct.lid k H ((ε).rTensor H ((Δ) (r.f x))) = _
  rw [rTensor_counit_comul]
  simp

theorem reduce_right (he : ∀ x, π (e x) = (ε) (r.f x))
    (hd : ∀ x, (r.tensor r).f (d x) = (Δ) (r.f x)) (x : A) :
    r.f (onRight e (d x)) = r.f x := by
  have red (z : A₂) : r.f (onRight e z) = onRight (ε₀) ((r.tensor r).f z) := by
    induction z using TensorProduct.inductionOn with
    | add a b ha hb => simp only [map_add,ha,hb]
    | tmul a b => rw [onRight_tmul,map_smulₛₗ,he,Reduction.tensor_tmul,onRight_tmul]; rfl
  rw [red,hd]
  change TensorProduct.rid k H ((ε).lTensor H ((Δ) (r.f x))) = _
  rw [lTensor_counit_comul]
  simp

variable [IsAdicComplete (Ideal.span {t}) R] [IsDomain R] [FiniteDimensional k H]
  [IsSemisimpleRing H]

theorem counit_identities (hr : ∀ x y, r.f (x*y) = r.f x * r.f y)
    (h : Residue π t) (nt : t ≠ 0) (he : ∀ x, π (e x) = (ε) (r.f x))
    (hd : ∀ x, (r.tensor r).f (d x) = (Δ) (r.f x))
    (hc : ∀ x, d.toLinearMap.rTensor A (d x) = splitLast d.toLinearMap (d x)) :
    (∀ x, onLeft e (d x) = x) ∧ (∀ x, onRight e (d x) = x) := by
  have preserve (L : A →ₐ[R] A) (hL : ∀ x, r.f (L x) = r.f x) (x : A) :
      e (L x) = e x := by
    have eq : (e.comp L).toLinearMap = e.toLinearMap :=
      character_unique hr h nt (ε₀) (map_mul (e.comp L)) (map_mul e)
        (fun y => (he (L y)).trans (congrArg (ε) (hL y))) he
    exact LinearMap.congr_fun eq x
  have l := reduce_left e d he hd
  have a := reduce_right e d he hd
  exact ⟨fixed_of_idempotent h ((onLeft e).comp d).toLinearMap l
      (left_idem e d hc (preserve ((onLeft e).comp d) l)),
    fixed_of_idempotent h ((onRight e).comp d).toLinearMap a
      (right_idem e d hc (preserve ((onRight e).comp d) a))⟩

end CatLib.HopfLifting
