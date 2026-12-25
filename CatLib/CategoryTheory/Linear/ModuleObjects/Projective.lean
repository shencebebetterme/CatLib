/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-25 11:38:53 +08:00
-/
module

public import CatLib.CategoryTheory.Linear.ModuleObjects.Centralizer
public import CatLib.CategoryTheory.Linear.ModuleObjects.Flat

/-! # Base change in degree one for finite projective coefficients

For commutative coefficients there is no flatness condition on the Hom
spaces. For arbitrary algebras it suffices for the endomorphism algebra
of the functor to be flat over the ground ring.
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

open scoped TensorProduct

variable {L : Type*} [CommRing L] [Algebra k L]
variable (k K) (F : C ⥤ D) [F.Additive] [F.Linear k]
  [Module.Finite k K] [Module.Projective k K] [HasFiniteBiproducts C] [HasCokernels C]

/-- Proposition 3 in degree one for finite projective coefficients and flat endomorphisms. -/
def flatEquiv [Module.Flat k (End F)] :
    Subalgebra.center k K ⊗[k] End F ≃ₐ[k] End (lift k K F) :=
  AlgEquiv.ofBijective _ ((centralizer_criterion k K F).mpr (fromCenter_bijective _ _ _))

theorem flatEquiv_apply [Module.Flat k (End F)] (a : Subalgebra.center k K) (s : End F)
    (X : ModuleObjects k K C) :
    hom ((flatEquiv k K F (a ⊗ₜ[k] s)).asHom.app X) =
      s.asHom.app X.obj ≫ F.map (X.ρ a.val).asHom := rfl


omit [HasFiniteBiproducts C] [HasCokernels C] in
theorem restrict_scalarChange (x : L ⊗[k] End F) :
    restrict k L F (scalarChange k L F x) = representation k L F x := by
  induction x using TensorProduct.inductionOn with
  | tmul a s => rfl
  | add x y hx hy => rw [map_add, map_add, map_add, hx, hy]

variable (L) [Module.Finite k L] [Module.Projective k L]

theorem commutative_bijective : Function.Bijective (scalarChange k L F) := by
  have h : (restrict k L F) ∘ (scalarChange k L F) = rawEquiv k L F :=
    funext fun x => restrict_scalarChange k F x
  have b := h.symm ▸ (rawEquiv k L F).bijective
  exact b.of_comp_left (restrict_injective k L F)

/-- Proposition 3 in degree one over arbitrary commutative rings, for a finite
projective commutative coefficient algebra. Right exactness of F is unnecessary. -/
def projectiveEquiv : L ⊗[k] End F ≃ₐ[k] End (lift k L F) :=
  AlgEquiv.ofBijective _ (commutative_bijective k L F)

theorem projectiveEquiv_apply (a : L) (s : End F) (X : ModuleObjects k L C) :
    hom ((projectiveEquiv k L F (a ⊗ₜ[k] s)).asHom.app X) =
      s.asHom.app X.obj ≫ F.map (X.ρ a).asHom := rfl

theorem commutative_baseChange : Function.Bijective (baseChange k L F) :=
  (baseChange_bijective_iff k L F).mpr (commutative_bijective k L F)


end CatLib.ModuleObjects
