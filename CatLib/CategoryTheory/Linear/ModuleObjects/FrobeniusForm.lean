/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-25 11:48:32 +08:00
-/
module

public import CatLib.CategoryTheory.Linear.ModuleObjects.Frobenius

/-! # The pairing criterion for the regular left module
-/

@[expose] public section
noncomputable section
namespace CatLib.ModuleObjects
open CategoryTheory Category Limits
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000

universe u v w
variable {k K : Type*} [CommRing k] [Ring K] [Algebra k K]
  {C D : Type*} [Category* C] [Category* D] [Preadditive C] [Preadditive D]
  [Linear k C] [Linear k D]


/-- Send b to the functional a ↦ l(ab). -/
def form (l : K →ₗ[k] k) : K →ₗ[k] (K →ₗ[k] k) where
  toFun b := l.comp ((Algebra.lmul k K).toLinearMap.flip b)
  map_add' a b := by
    apply LinearMap.ext
    intro c
    change l (c * (a+b)) = l (c*a) + l (c*b)
    rw [mul_add, map_add]
  map_smul' r b := by
    apply LinearMap.ext
    intro c
    change l (c * (r • b)) = r • l (c*b)
    rw [mul_smul_comm, map_smul]

theorem form_apply (l : K →ₗ[k] k) (b a : K) : form l b a = l (a*b) := rfl

variable (k K) in
theorem frobenius_iff_form :
    IsFrobenius k K ↔ ∃ l : K →ₗ[k] k, Function.Bijective (form l) := by
  constructor
  · rintro ⟨e, he⟩
    refine ⟨e 1, ?_⟩
    have h : ⇑(form (e 1)) = ⇑e := by
      funext b
      apply LinearMap.ext
      intro a
      rw [form_apply, ← he, mul_one]
    rw [h]
    exact e.bijective
  · rintro ⟨l, h⟩
    refine ⟨LinearEquiv.ofBijective (form l) h, fun a b c => ?_⟩
    exact congrArg l (mul_assoc c a b).symm

end CatLib.ModuleObjects
