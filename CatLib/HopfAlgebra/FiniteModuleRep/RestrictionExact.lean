/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-11 21:02:56 +08:00
-/
module

public import CatLib.CategoryTheory.Abelian.FiniteRightAdjoint
public import CatLib.HopfAlgebra.FiniteModuleRep.Restriction
public import CatLib.HopfAlgebra.FiniteModuleRep.TwistEvaluation

/-! # Exact and dominant restriction of representations (EGNO 6.2.6)

Restriction leaves underlying vector spaces unchanged, so it is exact.
For a subalgebra of a finite-dimensional algebra, the regular representation
of the subalgebra embeds in the restriction of the regular representation.
Finite sums of this inclusion give the required subquotient presentations.
-/

@[expose] public section
noncomputable section
namespace CatLib.FiniteModuleRep

open CategoryTheory Limits
attribute [local instance] Abelian.hasFiniteBiproducts
set_option backward.isDefEq.respectTransparency false

universe u v w
variable (k : Type u) [Field k] {B : Type v} {H : Type w} [Ring B] [Ring H]
    [Algebra k B] [Algebra k H] (f : B →ₐ[k] H)

instance restrict_preservesFiniteLimits : PreservesFiniteLimits (restrict k f) := by
  have : PreservesFiniteLimits (restrict k f ⋙ forget k B) :=
    inferInstanceAs (PreservesFiniteLimits (forget k H))
  exact preservesFiniteLimits_of_reflects_of_preserves _ (forget k B)

instance restrict_preservesFiniteColimits : PreservesFiniteColimits (restrict k f) := by
  have : PreservesFiniteColimits (restrict k f ⋙ forget k B) :=
    inferInstanceAs (PreservesFiniteColimits (forget k H))
  exact preservesFiniteColimits_of_reflects_of_preserves _ (forget k B)

section Regular
variable {k} {P : FiniteModuleRep k B} {p : P.V} (hp : Function.Bijective (P.eval p))

/-- A vector in any representation determines an intertwiner out of the
regular representation, expressed in the coordinates given by evaluation at p. -/
def fromRegularEval {Y : FiniteModuleRep k B} (y : Y.V) : P ⟶ Y where
  hom := ModuleCat.ofHom (Y.eval y ∘ₗ (LinearEquiv.ofBijective _ hp).symm.toLinearMap)
  comm a x := by
    obtain ⟨b, rfl⟩ := hp.surjective x
    let e := LinearEquiv.ofBijective _ hp
    change Y.eval y (e.symm (P.ρ a (P.eval p b))) = Y.ρ a (Y.eval y (e.symm (P.eval p b)))
    have h (b : B) : e.symm (P.eval p b) = b := e.symm_apply_apply b
    rw [show P.ρ a (P.eval p b) = P.eval p (a * b) by simp, h, h]
    simp

@[simp] theorem fromRegularEval_apply {Y : FiniteModuleRep k B} (y : Y.V) (b : B) :
    (fromRegularEval hp y).hom.hom (P.eval p b) = Y.eval y b :=
  congrArg (Y.eval y) ((LinearEquiv.ofBijective _ hp).symm_apply_apply b)

include hp in
/-- A representation carrying a free cyclic generator separates morphisms. -/
theorem isSeparator_of_bijective_eval : IsSeparator P := by
  apply (Preadditive.isSeparator_iff P).mpr
  intro X Y g h
  refine hom_ext (ModuleCat.hom_ext (LinearMap.ext fun x => ?_))
  have vanishes := congrArg (fun u : P ⟶ Y => u.hom.hom (P.eval p 1)) (h (fromRegularEval hp x))
  change g.hom.hom ((fromRegularEval hp x).hom.hom (P.eval p 1)) = 0 at vanishes
  rw [fromRegularEval_apply] at vanishes
  simpa using vanishes

end Regular

/-- A regular subrepresentation in a restricted representation suffices
for dominance, even when the ambient algebra is infinite dimensional. -/
theorem restrict_dominant_of_injective_eval (X : FiniteModuleRep k H) (x : X.V)
    (hx : Function.Injective (((restrict k f).obj X).eval x)) : IsDominant (restrict k f) := by
  classical
  let : FiniteDimensional k B := FiniteDimensional.of_injective _ hx
  obtain ⟨P, p, hp⟩ := exists_bijective_eval k B
  let i : P ⟶ (restrict k f).obj X := fromRegularEval hp x
  have : Mono i := by
    apply (forget k B).mono_of_mono_map
    apply (ModuleCat.mono_iff_injective _).mpr
    exact hx.comp (LinearEquiv.ofBijective _ hp).symm.injective
  intro Y
  let n := Module.finrank k (P ⟶ Y)
  let V (_ : Fin n) := X
  let W (_ : Fin n) := P
  let a : (⨁ W) ⟶ Y := biproduct.desc (Module.finBasis k (P ⟶ Y))
  have : Epi a := FiniteRightAdjoint.epi_basisDesc k P Y (isSeparator_of_bijective_eval hp)
  exact ⟨⨁ V, ⨁ W, biproduct.map (fun _ : Fin n => i) ≫ ((restrict k f).mapBiproduct V).inv,
    a, inferInstance, inferInstance⟩

/-- Restriction along a subalgebra inclusion of a finite-dimensional
algebra is dominant in the subquotient sense of EGNO 1.8.3. -/
theorem restrict_dominant [FiniteDimensional k H] (hf : Function.Injective f) :
    IsDominant (restrict k f) := by
  obtain ⟨X, x, hx⟩ := exists_bijective_eval k H
  exact restrict_dominant_of_injective_eval k f X x (hx.injective.comp hf)

end CatLib.FiniteModuleRep
