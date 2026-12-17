/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-08 21:56:25 +08:00
-/
module

public import CatLib.FusionRing.CentralInvolution
public import Mathlib.RingTheory.TwoSidedIdeal.Kernel
public import Mathlib.RingTheory.Congruence.Hom
public import Mathlib.RingTheory.TensorProduct.Maps

/-! # Scalar extension of a two-sided principal quotient -/

@[expose] public section
noncomputable section
namespace CatLib.CentralInvolution
open scoped TensorProduct
variable {A R S : Type*} [CommRing A] [Ring R] [Ring S] [Algebra A R] [Algebra A S]

/-- An algebra map killing the generator factors through its two-sided quotient. -/
def quotientLift (a : R) (f : R →ₐ[A] S) (zero : f a = 0) : quotient a →ₐ[A] S := by
  let J := TwoSidedIdeal.span ({a} : Set R)
  have incl : J ≤ TwoSidedIdeal.ker f.toRingHom := TwoSidedIdeal.span_le.mpr
    (Set.singleton_subset_iff.mpr ((TwoSidedIdeal.mem_ker _).mpr zero))
  exact J.ringCon.liftₐ f fun x y h => (TwoSidedIdeal.ker_ringCon _).mp
    (((TwoSidedIdeal.ker _).rel_iff x y).mpr (incl ((J.rel_iff x y).mp h)))

@[simp] theorem quotientLift_apply (a : R) (f : R →ₐ[A] S) (zero : f a = 0) (x : R) :
    quotientLift a f zero (quotientMap a x) = f x := rfl

variable (A) (k : Type*) [CommRing k] [Algebra A k]

/-- Scalar extension of a two-sided principal quotient, including when the
original algebra is noncommutative. No flatness assumption is needed. -/
def baseChangePrincipalQuotientEquiv (a : R) :
    quotient ((1:k) ⊗ₜ[A] a) ≃ₐ[k] k ⊗[A] quotient a := by
  let t := (1:k) ⊗ₜ[A] a
  let Q := (TwoSidedIdeal.span ({a} : Set R)).ringCon.mkₐ A
  let P := (TwoSidedIdeal.span ({t} : Set (k ⊗[A] R))).ringCon.mkₐ k
  let F := Algebra.TensorProduct.map (AlgHom.id k k) Q
  have killF : F t = 0 := by
    simp only [F,t,Algebra.TensorProduct.map_tmul,AlgHom.coe_id,id_eq]
    change (1:k) ⊗ₜ[A] quotientMap a a = 0
    simp
  let forward := quotientLift t F killF
  let H : R →ₐ[A] quotient t := (P.restrictScalars A).comp Algebra.TensorProduct.includeRight
  have killH : H a = 0 := quotientMap_self t
  let G := quotientLift a H killH
  let backward := AlgHom.liftEquiv A k _ _ G
  have fg (s : k) (x : R) : forward (P (s ⊗ₜ[A] x)) = s ⊗ₜ[A] Q x := rfl
  have bg (s : k) (x : R) : backward (s ⊗ₜ[A] Q x) = P (s ⊗ₜ[A] x) := by
    change s • P ((1:k) ⊗ₜ[A] x) = _
    rw [← map_smul,TensorProduct.smul_tmul',smul_eq_mul,mul_one]
  refine AlgEquiv.ofAlgHom forward backward ?_ ?_
  · apply Algebra.TensorProduct.ext'
    intro s x
    obtain ⟨x,rfl⟩ := (TwoSidedIdeal.span ({a} : Set R)).ringCon.mk'_surjective x
    exact (congrArg forward (bg s x)).trans (fg s x)
  · apply DFunLike.ext
    intro x
    obtain ⟨z,rfl⟩ := (TwoSidedIdeal.span ({t} : Set (k ⊗[A] R))).ringCon.mk'_surjective x
    change backward (forward (P z)) = P z
    induction z using TensorProduct.inductionOn with
    | tmul s x => rw [fg,bg]
    | add x y hx hy => simp only [map_add,hx,hy]

@[simp] theorem baseChangePrincipalQuotientEquiv_tmul (a x : R) (s : k) :
    baseChangePrincipalQuotientEquiv A k a (quotientMap ((1:k) ⊗ₜ[A] a) (s ⊗ₜ[A] x)) =
      s ⊗ₜ[A] quotientMap a x := rfl

/-- An alternative expression for the extended relation can be used in the source quotient. -/
def baseChangePrincipalQuotientEquivOfEq (a : R) {t : k ⊗[A] R} (h : t = (1:k) ⊗ₜ[A] a) :
    quotient t ≃ₐ[k] k ⊗[A] quotient a := h ▸ baseChangePrincipalQuotientEquiv A k a

@[simp] theorem baseChangePrincipalQuotientEquivOfEq_tmul (a x : R) (s : k)
    {t : k ⊗[A] R} (h : t = (1:k) ⊗ₜ[A] a) :
    baseChangePrincipalQuotientEquivOfEq A k a h (quotientMap t (s ⊗ₜ[A] x)) =
      s ⊗ₜ[A] quotientMap a x := by subst t; rfl

/-- Splitting a central involution after extending scalars yields the scalar
extensions of its two integral factors. -/
def baseChangeIntegralSignQuotients (ε : R) (central : ∀ r, Commute ε r)
    (square : ε^2 = 1) (two : IsUnit (2:k)) :
    k ⊗[A] R ≃ₐ[k] (k ⊗[A] quotient (ε-1)) × (k ⊗[A] quotient (ε+1)) :=
  (baseChangeQuotientProductEquiv A k ε central square two).trans (AlgEquiv.prodCongr
    (baseChangePrincipalQuotientEquivOfEq A k (ε-1) (by
      rw [TensorProduct.tmul_sub,Algebra.TensorProduct.one_def]))
    (baseChangePrincipalQuotientEquivOfEq A k (ε+1) (by
      rw [TensorProduct.tmul_add,Algebra.TensorProduct.one_def])))

@[simp] theorem baseChangeIntegralSignQuotients_tmul (ε : R) (central : ∀ r, Commute ε r)
    (square : ε^2 = 1) (two : IsUnit (2:k)) (s : k) (x : R) :
    baseChangeIntegralSignQuotients A k ε central square two (s ⊗ₜ[A] x) =
      (s ⊗ₜ[A] quotientMap (ε-1) x,s ⊗ₜ[A] quotientMap (ε+1) x) := by
  apply Prod.ext
  · exact baseChangePrincipalQuotientEquivOfEq_tmul A k _ x s _
  · exact baseChangePrincipalQuotientEquivOfEq_tmul A k _ x s _

end CatLib.CentralInvolution
