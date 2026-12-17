/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-11 20:19:36 +08:00
-/
module

public import CatLib.HopfAlgebra.Reduced.Euler
public import Mathlib.RingTheory.FiniteStability
public import Mathlib.RingTheory.Bialgebra.TensorProduct

/-! # Translating a neighborhood of the identity to a field-valued point (EGNO 5.10.5) -/

@[expose] public section
noncomputable section
namespace CatLib.HopfReduction

open WithConv Algebra.TensorProduct
open scoped TensorProduct
set_option backward.isDefEq.respectTransparency false

variable {k A K : Type*} [Field k] [CommRing A] [Bialgebra k A] [Field K] [Algebra k K]

local notation "L" => (includeLeft : K →ₐ[k] K ⊗[k] A)
local notation "ιA" => (includeRight : A →ₐ[k] K ⊗[k] A)
local notation "X" => WithConv (A →ₐ[k] K)

/-- Pullback by left translation, restricted to the original coordinate ring. -/
def shift (χ : X) : A →ₐ[k] K ⊗[k] A :=
  (toConv ((L).comp χ.ofConv) * toConv ιA).ofConv

/-- Pullback by left translation after extension of scalars. -/
def translate (χ : X) : K ⊗[k] A →ₐ[k] K ⊗[k] A :=
  lift L (shift χ) (fun _ _ => Commute.all ..)

/-- Evaluating a function after scalar extension at a given point. -/
def evaluate (χ : X) : K ⊗[k] A →ₐ[k] K :=
  lift (AlgHom.id k K) χ.ofConv (fun _ _ => Commute.all ..)

/-- Restrict the composite of two translations back to the coordinate ring. -/
theorem translate_shift (χ ψ : X) (h : χ * ψ = 1) (a : A) :
    translate ψ (shift χ a) = ιA a := by
  have le : (translate ψ).comp L = L := lift_comp_includeLeft ..
  have ri : (translate ψ).comp ιA = shift ψ := lift_comp_includeRight' ..
  have one : toConv ((L).comp (χ * ψ).ofConv) = 1 := by
    rw [h]
    apply WithConv.ext
    apply AlgHom.ext
    intro x
    change L (algebraMap k K (Coalgebra.counit x)) =
      algebraMap k (K ⊗[k] A) (Coalgebra.counit x)
    rw [AlgHom.commutes]
  rw [AlgHom.comp_convMul_distrib] at one
  have e : (translate ψ).comp (shift χ) = ιA := by
    unfold shift
    rw [AlgHom.comp_convMul_distrib, ← AlgHom.comp_assoc, le, ri]
    change (toConv ((L).comp χ.ofConv) *
      (toConv ((L).comp ψ.ofConv) * toConv ιA)).ofConv = ιA
    rw [← mul_assoc, show toConv ((L).comp χ.ofConv) * toConv ((L).comp ψ.ofConv) = 1 from one,
      one_mul]
  exact DFunLike.congr_fun e a

theorem evaluate_translate (χ ψ : X) (h : ψ * χ = 1) (z : K ⊗[k] A) :
    evaluate χ (translate ψ z) = Coalgebra.counit (R := K) z := by
  have le : (evaluate χ).comp L = AlgHom.id k K := lift_comp_includeLeft ..
  have ri : (evaluate χ).comp ιA = χ.ofConv := lift_comp_includeRight' ..
  have e : (evaluate χ).comp (shift ψ) = (1 : X).ofConv := by
    unfold shift
    rw [AlgHom.comp_convMul_distrib, ← AlgHom.comp_assoc, le, ri]
    exact congrArg ofConv h
  induction z with
  | tmul c a =>
    change evaluate χ (L c * shift ψ a) = _
    rw [map_mul, show evaluate χ (L c) = c from DFunLike.congr_fun le c,
      show evaluate χ (shift ψ a) = _ from DFunLike.congr_fun e a]
    change c * algebraMap k K (Coalgebra.counit a) = Coalgebra.counit (R := k) a • c
    rw [Algebra.smul_def, mul_comm]
  | add u v hu hv => rw [map_add, map_add, map_add, hu, hv]

/-- A point annihilating the annihilator of `x` has the same property over
the extension field. Extend the linear functional `ax ↦ χ(a)` from the ideal. -/
theorem evaluate_of_annihilator (χ : X) {x : A} (hχ : ∀ a : A, a * x = 0 → χ a = 0)
    (z : K ⊗[k] A) (hz : z * ιA x = 0) : evaluate χ z = 0 := by
  let f := LinearMap.mulRight k x
  have le : f.ker ≤ χ.ofConv.toLinearMap.ker := fun a ha => hχ a ha
  let u := f.ker.liftQ χ.ofConv.toLinearMap le
  obtain ⟨g, hg⟩ := (u.comp f.quotKerEquivRange.symm.toLinearMap).exists_extend
  have pair (a : A) : g (a * x) = χ a := by
    have he := LinearMap.congr_fun hg (f.rangeRestrict a)
    change g (a*x) = u (f.quotKerEquivRange.symm ⟨f a, f.mem_range_self a⟩) at he
    rw [LinearMap.quotKerEquivRange_symm_apply_image] at he
    exact he
  let p := LinearMap.mul' k K ∘ₗ g.lTensor K
  have he : evaluate χ z = p (z * ιA x) := by
    clear hz
    induction z with
    | tmul c a =>
      change c * χ a = p ((c ⊗ₜ[k] a) * ((1 : K) ⊗ₜ[k] x))
      rw [Algebra.TensorProduct.tmul_mul_tmul, mul_one]
      exact congrArg (c * ·) (pair a).symm
    | add u v hu hv => rw [map_add, add_mul, map_add, hu, hv]
  rw [he, hz, map_zero]

/-- At any invertible field-valued point of a finite-type monoid, every nilpotent
vanishes on a neighborhood. In particular its annihilator cannot vanish at that point. -/
theorem exists_not_vanishing [CharZero K] [Algebra.FiniteType k A] (χ ψ : X)
    (hr : χ * ψ = 1) (hl : ψ * χ = 1) {x : A} (hx : IsNilpotent x) :
    ∃ a : A, a * x = 0 ∧ χ a ≠ 0 := by
  by_contra! h
  have : IsNoetherianRing (K ⊗[k] A) := Algebra.FiniteType.isNoetherianRing K _
  obtain ⟨s, hs, hz⟩ := vanishes_near_one K (hx.map (shift χ))
  have hzero : translate ψ s * ιA x = 0 := by
    rw [← translate_shift χ ψ hr x, ← map_mul, hz, map_zero]
  have := evaluate_of_annihilator χ h (translate ψ s) hzero
  rw [evaluate_translate χ ψ hl] at this
  exact one_ne_zero (hs.symm.trans this)

end CatLib.HopfReduction
