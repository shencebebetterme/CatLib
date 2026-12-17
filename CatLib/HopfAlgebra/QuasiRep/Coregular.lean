/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-11 21:12:34 +08:00
-/
module

public import CatLib.HopfAlgebra.QuasiRep.Dual

/-! # The coregular action and the contragredient of the regular module

The left action on the linear dual of an algebra is the transpose of
right multiplication. Precomposition by a bijective antipode identifies
it with the contragredient of the regular representation. This calculation
does not need any dimension or splitting hypothesis on the algebra.
-/

@[expose] public section
noncomputable section
namespace CatLib
open CategoryTheory
set_option backward.isDefEq.respectTransparency false
universe u v

/-- The left module on the linear dual obtained by transposing right
multiplication. This action is local, to avoid changing scalar inference
on a vector-space dual. -/
@[instance_reducible] def coregularModule (k : Type u) (H : Type v) [Field k] [Ring H]
    [Algebra k H] : Module H (Module.Dual k H) where
  smul a φ := φ.comp (LinearMap.mulRight k a)
  one_smul φ := LinearMap.ext fun x => congrArg φ (mul_one x)
  mul_smul a b φ := LinearMap.ext fun x => congrArg φ (mul_assoc x a b).symm
  smul_zero _ := rfl
  smul_add _ _ _ := rfl
  add_smul a b φ := LinearMap.ext fun x => (congrArg φ (mul_add x a b)).trans (map_add φ _ _)
  zero_smul φ := LinearMap.ext fun x => (congrArg φ (mul_zero x)).trans (map_zero φ)

variable {k : Type u} {H : Type v} [Field k] [Ring H] [Algebra k H]

theorem coregularModule_smul (a : H) (φ : Module.Dual k H) (b : H) :
    letI := coregularModule k H
    (a • φ) b = φ (b * a) := rfl

namespace QuasiAntipode
variable {Q : QuasiBialgebra k H} (s : QuasiAntipode Q) (hS : Function.Bijective s.S)
    {X : FiniteModuleRep k H} {x : X.V} (hx : Function.Bijective (X.eval x))

include hS hx in
/-- An isomorphism from the regular representation to its contragredient
gives the Frobenius isomorphism. In these coordinates it sends b to the
functional c ↦ i(b · x)(S(c) · x). -/
theorem exists_frobeniusEquiv_of_selfDual (i : X ≅ s.dual X) :
    ∃ e : H ≃ₗ[k] Module.Dual k H, ∀ a b c : H, e (a * b) c = e b (c * a) := by
  let u := LinearEquiv.ofBijective (X.eval x) hx
  let v : X.V ≃ₗ[k] Module.Dual k X.V := ((FiniteModuleRep.forget k H).mapIso i).toLinearEquiv
  let w := (s.inverse hS).symm.trans u
  refine ⟨(u.trans v).trans w.dualMap, fun a b c => ?_⟩
  let S := QuasiBialgebra.unopAntipode s.S
  change (show Module.Dual k X.V from i.hom.hom (X.ρ (a * b) x)) (X.ρ (S c) x) =
    (show Module.Dual k X.V from i.hom.hom (X.ρ b x)) (X.ρ (S (c * a)) x)
  rw [show X.ρ (a * b) x = X.ρ a (X.ρ b x) by rw [map_mul]; rfl, i.hom.comm]
  rw [show S (c * a) = S a * S c from s.unop_mul c a, map_mul]
  rfl

end QuasiAntipode
end CatLib
