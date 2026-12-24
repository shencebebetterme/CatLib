/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-24 07:58:38 +08:00
-/
module

public import CatLib.HopfAlgebra.Exponent.Dimension
public import CatLib.HopfAlgebra.Exponent.Triangular
public import CatLib.HopfAlgebra.FiniteComodule

/-! # Bounding an equivariant square by a convolution period -/

@[expose] public section
noncomputable section
namespace CatLib.HopfExponent.Coaction
open WithConv Module Coalgebra
open scoped TensorProduct RingTheory.LinearMap
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000

universe u
variable {k H : Type u} [Field k] [Ring H] [HopfAlgebra k H]
    {V : Type*} [AddCommGroup V] [Module k V]
    (d : LeftCoaction k H V) (ρ : H →ₐ[k] End k V)
local notation "F" => WithConv (End k H)

/-- Apply a functional to the coaction coefficient and let the result act. -/
def evaluate (f : F) : End k V :=
  TensorProduct.lift (ρ.toLinearMap ∘ₗ f.ofConv) ∘ₗ d.coact

theorem evaluate_one : evaluate d ρ 1 = 1 := by
  have e (t : H ⊗[k] V) :
      TensorProduct.lift (ρ.toLinearMap ∘ₗ (1 : F).ofConv) t =
        TensorProduct.lid k V ((counit (R := k)).rTensor V t) := by
    induction t with
    | tmul a x =>
      change ρ ((1 : F).ofConv a) x = counit (R := k) a • x
      rw [LinearMap.convOne_apply,AlgHom.commutes,Algebra.algebraMap_eq_smul_one]
      rfl
    | add x y hx hy => simp only [map_add,hx,hy]
  apply LinearMap.ext
  intro v
  have h := LinearMap.congr_fun d.counit v
  rw [evaluate,LinearMap.comp_apply,e]
  change (counit (R := k)).rTensor V (d.coact v) = 1 ⊗ₜ[k] v at h
  rw [h,TensorProduct.lid_tmul,one_smul]
  rfl

theorem evaluate_mul (f g : F) (v : V) :
    evaluate d ρ (f*g) v =
      TensorProduct.lift (ρ.toLinearMap ∘ₗ f.ofConv)
        ((evaluate d ρ g).lTensor H (d.coact v)) := by
  let L := TensorProduct.lift (ρ.toLinearMap ∘ₗ f.ofConv)
  let M := TensorProduct.lift (ρ.toLinearMap ∘ₗ g.ofConv)
  have e (t : H ⊗[k] H) (x : V) :
      ρ (LinearMap.mul' k H (TensorProduct.map f.ofConv g.ofConv t)) x =
      L (M.lTensor H (TensorProduct.assoc k H H V (t ⊗ₜ[k] x))) := by
    induction t with
    | tmul a b =>
      rw [TensorProduct.map_tmul,LinearMap.mul'_apply,map_mul]
      rfl
    | add a b ha hb =>
      simp only [map_add,LinearMap.add_apply,TensorProduct.add_tmul,ha,hb]
  have a (t : H ⊗[k] V) :
      TensorProduct.lift (ρ.toLinearMap ∘ₗ (f*g).ofConv) t =
      L (M.lTensor H (TensorProduct.assoc k H H V ((comul (R := k)).rTensor V t))) := by
    induction t with
    | tmul b x => exact e (comul b) x
    | add s t hs ht => simp only [map_add,hs,ht]
  have h := LinearMap.congr_fun d.coassoc v
  change d.coact.lTensor H (d.coact v) =
    TensorProduct.assoc k H H V ((comul (R := k)).rTensor V (d.coact v)) at h
  rw [evaluate,LinearMap.comp_apply,a,← h,← LinearMap.lTensor_comp_apply]
  rfl

variable (s : End k V) (hs : ∀ x, d.coact (s x) = s.lTensor H (d.coact x))
    (sq : s^2 = evaluate d ρ (toConv LinearMap.id))
include hs sq

theorem power (n : ℕ) : s^(2*n) = evaluate d ρ (toConv LinearMap.id ^ n) := by
  induction n with
  | zero => simp [evaluate_one]
  | succ n ih =>
    rw [mul_add,mul_one,pow_add,ih,pow_succ (toConv LinearMap.id : F)]
    apply LinearMap.ext
    intro x
    rw [End.mul_apply,evaluate_mul,← sq,pow_two,End.mul_apply]
    simp only [evaluate,LinearMap.comp_apply,hs]
    rw [LinearMap.lTensor_mul,End.mul_apply]

theorem period {n : ℕ} (p : Period k H n) : s^(2*n) = 1 := by
  have h : (toConv LinearMap.id : F)^n = 1 := by
    unfold Period ordinary at p
    rw [pow_zero] at p
    exact ofConv_injective p
  rw [power d ρ s hs sq,h,evaluate_one]

variable [FiniteDimensional k H]

theorem order (inv : HopfAlgebra.antipode k (A := H)^2 = 1) :
    orderOf s ∣ 2 * exponent k H :=
  orderOf_dvd_iff_pow_eq_one.mpr (period d ρ s hs sq ((period_iff k H inv _).mpr dvd_rfl))

end CatLib.HopfExponent.Coaction
