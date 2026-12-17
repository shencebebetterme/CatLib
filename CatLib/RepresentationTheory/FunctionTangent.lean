/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-12 13:49:06 +08:00
-/
module

public import CatLib.HopfAlgebra.FiniteDualCoalgebra
public import Mathlib.RepresentationTheory.Basic
public import Mathlib.RingTheory.TensorProduct.Basic

/-! # Differentiating matrix coefficients at the identity

Consider a field-valued point σ of the function ring on G and a tangent
vector d at σ. On matrix coefficients, translation by the inverse sends
this to a tangent vector at the identity. We use the finite tensor
expansion of the function (g,h) ↦ f(g⁻¹h). The construction only requires
G to be an abstract group.
-/

@[expose] public section
noncomputable section
namespace CatLib.RepresentationTheory
open TensorProduct Module
open scoped TensorProduct

variable {k G K : Type*} [Field k] [Group G] [Field K] [Algebra k K]

/-- An extension-valued point and a first-order variation at that point. -/
structure FunctionTangent (k G K : Type*) [Field k] [Field K] [Algebra k K] where
  point : (G → k) →ₐ[k] K
  diff : (G → k) →ₗ[k] K
  leibniz : ∀ f g, diff (f * g) = point f * diff g + point g * diff f

namespace FunctionTangent

local notation "A" => (G → k)
local notation "B" => (G → k) ⊗[k] (G → k)

section
omit [Group G]

/-- The two-variable function determined by a tensor. -/
def kernelMap : B →ₗ[k] (G → G → k) :=
  LinearMap.pi fun g => LinearMap.pi fun h =>
    FiniteDual.pair (LinearMap.proj g) (LinearMap.proj h)

@[simp] theorem kernelMap_tmul (a b : A) (g h : G) :
    kernelMap (a ⊗ₜ[k] b) g h = a g * b h := rfl

theorem kernelMap_injective :
    Function.Injective (kernelMap (G := G) (k := k)) := by
  intro s t e
  exact FiniteDual.tensor_ext (fun i => LinearMap.proj i) (fun i => LinearMap.proj i)
    (fun _ _ => funext) (fun _ _ => funext) (fun g h => congrFun (congrFun e g) h)

theorem kernelMap_mul (a b : B) : kernelMap (a * b) = kernelMap a * kernelMap b := by
  ext g h
  induction a with
  | tmul f x =>
    induction b with
    | tmul p y => simp [Algebra.TensorProduct.tmul_mul_tmul, mul_mul_mul_comm]
    | add a b ha hb => simp_all [mul_add]
  | add a b ha hb => simp_all [add_mul]

end

/-- A linear choice of tensor representative. Only values on functions
with a finite tensor expansion will be used. -/
def translate : A →ₗ[k] B :=
  (kernelMap (G := G) (k := k)).leftInverse.comp (show A →ₗ[k] G → G → k from {
    toFun := fun f g h => f (g⁻¹ * h)
    map_add' := fun _ _ => rfl
    map_smul' := fun _ _ => rfl })

/-- The tensor representative is unique whenever one exists. -/
theorem translate_eq {f : A} {z : B} (hz : ∀ g h, kernelMap z g h = f (g⁻¹ * h)) :
    translate f = z := by
  change (kernelMap (G := G) (k := k)).leftInverse (fun g h => f (g⁻¹ * h)) = z
  rw [show (fun g h => f (g⁻¹ * h)) = kernelMap z from (funext fun g => funext (hz g)).symm]
  exact LinearMap.leftInverse_apply_of_inj (LinearMap.ker_eq_bot.mpr kernelMap_injective) z

/-- A function with a finite translate tensor. -/
def Representative (f : A) : Prop := ∀ g h, kernelMap (translate f) g h = f (g⁻¹ * h)

theorem translate_mul {a b : A} (ha : Representative a) (hb : Representative b) :
    translate (a * b) = translate a * translate b := by
  apply translate_eq
  intro g h
  simp [kernelMap_mul, ha g h, hb g h]

variable (t : FunctionTangent k G K)

section
omit [Group G]

/-- Differentiate only the second argument, evaluating both at the same point. -/
def second : B →ₗ[k] K :=
  TensorProduct.lift ((LinearMap.mul k K).compl₁₂ t.point.toLinearMap t.diff)

@[simp] theorem second_tmul (a b : A) : t.second (a ⊗ₜ[k] b) = t.point a * t.diff b := rfl

def diagonal : B →ₗ[k] A := LinearMap.mul' k A

@[simp] theorem diagonal_tmul (a b : A) : diagonal (a ⊗ₜ[k] b) = a * b := rfl

theorem second_mul (z w : B) :
    t.second (z * w) = t.point (diagonal z) * t.second w +
      t.point (diagonal w) * t.second z := by
  induction z with
  | tmul a b =>
    induction w with
    | tmul c d =>
      simp only [Algebra.TensorProduct.tmul_mul_tmul, second_tmul, diagonal_tmul,
        map_mul, t.leibniz]
      ring
    | add c d hc hd => simp only [mul_add, map_add, hc, hd, add_mul]; ring
  | add a b ha hb => simp only [add_mul, map_add, ha, hb, mul_add]; ring

theorem diagonal_apply (z : B) (g : G) : diagonal z g = kernelMap z g g := by
  induction z with
  | tmul a b => rfl
  | add a b ha hb => simp [ha,hb]

end

theorem diagonal_translate {a : A} (ha : Representative a) :
    diagonal (translate a) = algebraMap k A (a 1) := by
  ext g
  rw [diagonal_apply, ha, inv_mul_cancel]
  rfl

/-- Left logarithmic derivative of the point, evaluated against a k-linear form. -/
def atOne (l : K →ₗ[k] k) : A →ₗ[k] k := l.comp (t.second.comp translate)

theorem atOne_mul (l : K →ₗ[k] k) {a b : A} (ha : Representative a) (hb : Representative b) :
    t.atOne l (a * b) = a 1 * t.atOne l b + b 1 * t.atOne l a := by
  simp only [atOne, LinearMap.comp_apply, translate_mul ha hb, second_mul,
    diagonal_translate ha, diagonal_translate hb, AlgHom.commutes, ← Algebra.smul_def,
    map_add, map_smul, smul_eq_mul]

end FunctionTangent
end CatLib.RepresentationTheory
