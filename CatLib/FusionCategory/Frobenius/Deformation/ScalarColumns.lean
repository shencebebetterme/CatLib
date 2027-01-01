/-
Copyright (c) 2027 shence.
Authors: shence
Created: 2027-01-01 10:05:41 +08:00
-/
module

public import CatLib.FusionCategory.Frobenius.Deformation.ColumnTests

/-! # Detecting eigenvalues by columns over the prime field
-/

@[expose] public section
noncomputable section
namespace CatLib.Frobenius.Deformation
open Function Set
open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 600000

open Module
variable {V X R E : Type} [Field R] [Field E] [Algebra R E]
    {P : X → Prop} {m : V → ℕ} {U : V → Prop}

theorem scalar_nonzero {x : E} (a : x ≠ 0) : ∃ χ : Dual R E, χ x ≠ 0 := by
  by_contra! h
  apply a
  apply (Free.chooseBasis R E).eval_injective
  rw [map_zero]
  exact LinearMap.ext h

namespace Probe

def scalars (φ : X → E) (χ : Dual R E) : X → R := χ ∘ φ

def column (p : Probe R X P) (φ : X → E) (a : E) (χ : Dual R E) :=
  p.eval fun x => χ (a * φ x)

/-- The test need not be evaluation at a point. All prime-field
projections together remember the full eigenvalue. -/
theorem column_injective (p : Probe R X P) (φ : X → E)
    (h : ∃ χ, p.eval (scalars φ χ) ≠ 0) : Function.Injective (p.column φ) := by
  rintro a b e
  by_contra ne
  obtain ⟨χ,nz⟩ := h
  let τ := χ.comp (LinearMap.mulLeft R (a-b)⁻¹)
  have z := sub_eq_zero.mpr (congrFun e τ)
  unfold column at z
  rw [← map_sub] at z
  apply nz
  refine Eq.trans (congrArg p.eval ?_) z
  funext x
  rw [Pi.sub_apply,← map_sub,← sub_mul]
  change χ (φ x) = χ ((a-b)⁻¹ * ((a-b) * φ x))
  rw [inv_mul_cancel_left₀ (sub_ne_zero.mpr ne)]

theorem eigenvalues (p : Probe R X P) {φ : X → E} {T : V → (X → R) → X → R}
    (h : p.Detects m U (scalars φ) T) {Z : ℕ → Set E} {c : ℕ → E} (hc : ∀ n, c n ≠ 0)
    (eig : ∀ n, ∀ z ∈ Z n, ∃ v, U v ∧ m v = n ∧
      ∀ (χ : Dual R E) (x : X), P x → T v (scalars φ χ) x = χ (c n * z * φ x)) :
    UniformValues Z := by
  apply h.2.reflect (fun n z => p.column φ (c n * z)) fun n _ _ e =>
    mul_left_cancel₀ (hc n) (p.column_injective φ h.1 e)
  intro n z hz
  obtain ⟨v,u,a,e⟩ := eig n z hz
  exact ⟨v,u,a,funext fun χ => p.congr (e χ)⟩

end Probe

end CatLib.Frobenius.Deformation
