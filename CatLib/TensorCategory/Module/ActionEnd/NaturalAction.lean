/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-19 16:30:40 +08:00
-/
module

public import CatLib.TensorCategory.Module.ActionEnd.SimpleProbes
public import CatLib.TensorCategory.Module.InternalEnd

/-! # Algebras acting naturally on every object of a module category -/

@[expose] public section
noncomputable section
namespace CatLib.ActionEnd
open CategoryTheory MonoidalCategory MonoidalLeftAction Limits Category MonObj
open scoped MonoidalLeftAction Classical
attribute [local instance] Abelian.hasFiniteBiproducts
set_option maxHeartbeats 900000
set_option maxRecDepth 4096
set_option backward.isDefEq.respectTransparency false

/-- A single algebra of operations acting compatibly with every morphism. -/
structure NaturalAction {C : Type*} [Category* C] [MonoidalCategory C] (R : Mon C)
    (M : Type*) [Category* M] [MonoidalLeftAction C M] where
  act : actionLeft M R.X ⟶ 𝟭 M
  one (m : M) : η[R.X] ⊵ₗ m ≫ act.app m = (λₗ[C] m).hom
  mul (m : M) : μ[R.X] ⊵ₗ m ≫ act.app m =
    (αₗ R.X R.X m).hom ≫ R.X ⊴ₗ act.app m ≫ act.app m

namespace NaturalAction
variable {C M : Type*} [Category* C] [MonoidalCategory C] [Category* M]
    [MonoidalLeftAction C M] {R S : Mon C} (a : NaturalAction R M)

/-- Evaluate a generalized element objectwise. -/
def eval {T : C} (f : T ⟶ R.X) (m : M) : T ⊙ₗ m ⟶ m := f ⊵ₗ m ≫ a.act.app m

theorem natural {T : C} (f : T ⟶ R.X) {m n : M} (g : m ⟶ n) :
    T ⊴ₗ g ≫ a.eval f n = a.eval f m ≫ g := by
  unfold eval
  rw [action_exchange_assoc,assoc]
  exact congrArg (f ⊵ₗ m ≫ ·) (a.act.naturality g)

theorem eval_mul {T U : C} (f : T ⟶ R.X) (g : U ⟶ R.X) (m : M) :
    a.eval ((f ⊗ₘ g) ≫ μ[R.X]) m =
      (αₗ T U m).hom ≫ T ⊴ₗ a.eval g m ≫ a.eval f m := by
  have w := actionAssocIso_hom_naturality f g (𝟙 m)
  rw [actionHom_id,actionHom_id,actionHom_def'] at w
  unfold eval
  rw [comp_actionHomLeft,assoc,a.mul,← assoc,w,assoc,assoc,← action_exchange_assoc,
    actionHomRight_comp,assoc]
  rfl

/-- Restrict operations along an algebra homomorphism. -/
def restrict (i : S ⟶ R) : NaturalAction S M where
  act := (curriedAction C M).map i.hom ≫ a.act
  one m := by
    change η[S.X] ⊵ₗ m ≫ i.hom ⊵ₗ m ≫ a.act.app m = _
    rw [← comp_actionHomLeft_assoc,IsMonHom.one_hom,a.one]
  mul m := by
    change μ[S.X] ⊵ₗ m ≫ i.hom ⊵ₗ m ≫ a.act.app m = _
    rw [← comp_actionHomLeft_assoc,IsMonHom.mul_hom]
    exact a.eval_mul i.hom i.hom m

theorem eval_restrict (i : S ⟶ R) {T : C} (f : T ⟶ S.X) (m : M) :
    (a.restrict i).eval f m = a.eval (f ≫ i.hom) m := by
  unfold eval
  rw [comp_actionHomLeft,assoc]
  rfl

variable {m : M} {X : C} (h : ModuleInternalHom C m m X)

private theorem apply_eq (h : ModuleInternalHom C m m X) {T : C} (p : T ⟶ X) :
    h.homEquiv p = p ⊵ₗ m ≫ h.eval := h.homEquiv_eq p

/-- Action on an object as an algebra map into its internal endomorphisms. -/
def toEnd : R ⟶ h.endAlgebra where
  hom := h.homEquiv.symm (a.act.app m)
  isMonHom_hom := by
    let p := h.homEquiv.symm (a.act.app m)
    have w : p ⊵ₗ m ≫ h.eval = a.act.app m := by
      rw [← apply_eq h]
      exact h.homEquiv.apply_symm_apply _
    constructor
    · change η[R.X] ≫ p = h.identity
      apply h.homEquiv.injective
      rw [apply_eq h,apply_eq h,comp_actionHomLeft,assoc,w,a.one,h.identity_eval]
    · change μ[R.X] ≫ p = (p ⊗ₘ p) ≫ h.composition h h
      apply h.homEquiv.injective
      have j := actionAssocIso_hom_naturality p p (𝟙 m)
      rw [actionHom_id,actionHom_id,actionHom_def'] at j
      rw [apply_eq h,apply_eq h,comp_actionHomLeft,assoc,w,a.mul,
        comp_actionHomLeft,assoc,ModuleInternalHom.composition_eval,← assoc ((p ⊗ₘ p) ⊵ₗ m),j,assoc,assoc,
        ← action_exchange_assoc,w,← actionHomRight_comp_assoc,w]

theorem toEnd_eval {T : C} (f : T ⟶ R.X) :
    h.homEquiv (f ≫ (a.toEnd h).hom) = a.eval f m := by
  rw [apply_eq h,comp_actionHomLeft,assoc,← apply_eq h]
  exact congrArg (f ⊵ₗ m ≫ ·) (h.homEquiv.apply_symm_apply _)

end NaturalAction

end CatLib.ActionEnd
