/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-11 12:00:31 +08:00
-/
module

public import CatLib.AlgebraicGeometry.Units
public import Mathlib.Algebra.DualNumber

/-! # Tangent vectors of the affine unit group

A point `1 + εa` above the identity has inverse `1 - εa` because `ε² = 0`.
Thus the coordinate functions of the universal unit and its inverse have
differentials `a ↦ a` and `a ↦ -a` at the identity.
-/

@[expose] public section
noncomputable section
namespace CatLib.UnitsAlgebra
open TrivSqZeroExt
open scoped TensorProduct DualNumber
set_option backward.isDefEq.respectTransparency false

variable (k : Type*) [Field k] {E : Type*} [Ring E] [Algebra k E]

/-- The unit `1 + x` for an arbitrary square-zero element, with inverse `1 - x`. -/
def unitOfSquareZero {A : Type*} [Ring A] (x : A) (h : x * x = 0) : Aˣ where
  val := 1 + x
  inv := 1 - x
  val_inv := by rw [add_mul,one_mul,mul_sub,mul_one,h,sub_zero,sub_add_cancel]
  inv_val := by rw [sub_mul,one_mul,mul_add,mul_one,h,add_zero,add_sub_cancel_right]

/-- For `r² = 0` in the coefficient ring, `r ⊗ a` is also square-zero. -/
theorem squareZero_tmul {S : Type*} [CommRing S] [Algebra k S] {r : S} (hr : r * r = 0)
    (a : E) : (r ⊗ₜ[k] a) * (r ⊗ₜ[k] a) = 0 := by
  rw [Algebra.TensorProduct.tmul_mul_tmul,hr,TensorProduct.zero_tmul]

/-- The actual invertible element `1 + εa` with inverse `1 - εa`. -/
def tangentUnit (a : E) : (DualNumber k ⊗[k] E)ˣ :=
  unitOfSquareZero ((ε : DualNumber k) ⊗ₜ[k] a) (squareZero_tmul k DualNumber.eps_mul_eps a)

variable [Module.Finite k E]

/-- The dual-number point corresponding to the tangent vector `a` at `1`. -/
def tangent (a : E) : UnitsAlgebra k E →ₐ[k] DualNumber k := evaluate k E (tangentUnit k a)

/-- Evaluation at `1 + εa` gives the coefficient pair `(1ᵢ, aᵢ)`. -/
@[simp] theorem tangent_universal (a : E) (i : Index k E) :
    tangent k a (universal k E i) = inl (coords k (1 : E) i) + inr (coords k a i) := by
  rw [tangent,evaluate_universal]
  change coefficient k (1 + ε ⊗ₜ[k] a) i = _
  rw [Algebra.TensorProduct.one_def]
  ext <;> simp [coefficient,coords]

/-- Evaluation of inverse coordinates gives `(1ᵢ, -aᵢ)`. -/
@[simp] theorem tangent_inverse (a : E) (i : Index k E) :
    tangent k a (inverse k E i) = inl (coords k (1 : E) i) + inr (coords k (-a) i) := by
  rw [apply_inverse,tangent,
    show ∀ v : (DualNumber k ⊗[k] E)ˣ, point k E (evaluate k E v) = v from
      (pointsEquiv k E _).right_inv]
  change coefficient k (1 - ε ⊗ₜ[k] a) i = _
  rw [Algebra.TensorProduct.one_def]
  ext <;> simp [coefficient,coords]

/-- Reduction modulo `ε` gives the identity point. -/
@[simp] theorem fst_tangent (a : E) :
    (fstHom k k k).comp (tangent k a) = identity k E := by
  apply hom_ext
  intro i
  change (tangent k a (universal k E i)).fst = _
  rw [tangent_universal,identity,specialize_universal]
  simp

/-- Every dual-number point reducing to the identity is uniquely `1 + εa`. -/
def tangentEquiv (E : Type*) [Ring E] [Algebra k E] [Module.Finite k E] :
    E ≃ {p : UnitsAlgebra k E →ₐ[k] DualNumber k // (fstHom k k k).comp p = identity k E} where
  toFun a := ⟨tangent k a,fst_tangent k a⟩
  invFun p := (Module.finBasis k E).equivFun.symm (fun i => (p.val (universal k E i)).snd)
  left_inv a := by
    apply (Module.finBasis k E).equivFun.injective
    rw [LinearEquiv.apply_symm_apply]
    funext i
    change (tangent k a (universal k E i)).snd = coords k a i
    simp
  right_inv p := by
    apply Subtype.ext
    apply hom_ext k E
    intro i
    have h : (p.val (universal k E i)).fst = coords k (1 : E) i := by
      change ((fstHom k k k).comp p.val) _ = _
      rw [p.property,identity,specialize_universal]
      rfl
    have g := congrFun ((Module.finBasis k E).equivFun.apply_symm_apply
      (fun i => (p.val (universal k E i)).snd)) i
    dsimp only
    rw [tangent_universal]
    apply TrivSqZeroExt.ext
    · simp [h]
    · simpa only [snd_add,snd_inl,snd_inr,zero_add] using! g

/-- Linear coordinates `l(x)` expressed in the regular functions `vᵢ`. -/
def linearFunction (l : E →ₗ[k] k) (v : Index k E → UnitsAlgebra k E) : UnitsAlgebra k E :=
  ∑ i, l (Module.finBasis k E i) • v i

theorem linearFunction_apply (l : E →ₗ[k] k) {v : Index k E → UnitsAlgebra k E}
    (p : UnitsAlgebra k E →ₐ[k] k) (x : E) (h : ∀ i, p (v i) = coords k x i) :
    p (linearFunction k l v) = l x := by
  simp only [linearFunction,map_sum,map_smul,h,coords,smul_eq_mul]
  conv_rhs => rw [← (Module.finBasis k E).sum_repr x,map_sum]
  exact Finset.sum_congr rfl fun i _ => by rw [map_smul,smul_eq_mul,mul_comm]

theorem linearFunction_snd (l : E →ₗ[k] k) {v : Index k E → UnitsAlgebra k E}
    (p : UnitsAlgebra k E →ₐ[k] DualNumber k) (x : E) (h : ∀ i, (p (v i)).snd = coords k x i) :
    (p (linearFunction k l v)).snd = l x := by
  simp only [linearFunction,map_sum,map_smul,snd_sum,snd_smul,h,coords,smul_eq_mul]
  conv_rhs => rw [← (Module.finBasis k E).sum_repr x,map_sum]
  exact Finset.sum_congr rfl fun i _ => by rw [map_smul,smul_eq_mul,mul_comm]

/-- For each linear functional `l`, the functions `x ↦ l(x)` and `x ↦ l(x⁻¹)`
are regular on `Eˣ`, with first derivatives `l(a)` and `l(-a)` at `1`. -/
theorem exists_functions (l : E →ₗ[k] k) :
    ∃ b c : UnitsAlgebra k E,
      (∀ p : UnitsAlgebra k E →ₐ[k] k, p b = l (equiv k E p).val ∧ p c = l (equiv k E p).inv) ∧
      ∀ a : E, (tangent k a b).snd = l a ∧ (tangent k a c).snd = l (-a) := by
  refine ⟨linearFunction k l (universal k E),linearFunction k l (inverse k E),?_,?_⟩
  · intro p
    obtain ⟨u,rfl⟩ := (equiv k E).symm.surjective p
    change specialize k u _ = l (equiv k E (specialize k u)).val ∧
      specialize k u _ = l (equiv k E (specialize k u)).inv
    rw [equiv_specialize]
    exact ⟨linearFunction_apply k l _ _ (specialize_universal k u),
      linearFunction_apply k l _ _ (specialize_inverse k u)⟩
  · intro a
    exact ⟨linearFunction_snd k l _ _ (fun i => by simp),
      linearFunction_snd k l _ _ (fun i => by simp)⟩

end CatLib.UnitsAlgebra
