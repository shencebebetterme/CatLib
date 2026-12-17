/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-11 21:50:09 +08:00
-/
module

public import CatLib.TensorCategory.Module.OrbitScalars
public import CatLib.TensorCategory.Module.OrbitDetection
public import CatLib.TensorCategory.Module.DualLinear

/-! # The endomorphism algebra of the identity module functor (EGNO 7.12.6)

For a split exact module category its identity endomorphisms form the
algebra of functions on the simple orbits. An orbit may contain nonsimple,
nonsemisimple objects. The detection argument uses projective presentations
and applies on the entire orbit, with no finiteness assumption on its size.
-/

@[expose] public section
noncomputable section
namespace CatLib

open CategoryTheory MonoidalCategory MonoidalLeftAction Limits
set_option backward.isDefEq.respectTransparency false

variable (k : Type*) [Field k] {C M : Type*} [Category* C] [MonoidalCategory C]
    [RigidCategory C] [Abelian C] [Linear k C] [EnoughProjectives C]
    [Category* M] [Abelian M] [Linear k M] [MonoidalLeftAction C M]
    [LinearModuleCategory C M k] (h : IsExactModuleAction C M)

namespace ModuleFunctor

local notation "I" => ModuleFunctor.id C M
local notation "O" => ActionOrbit k h

/-- Values on all the components determine a transformation. -/
theorem idEnd_ext {a b : End I}
    (eq : ∀ (o : O) {X : M}, actionComponent k h o X → a.asHom.hom.app X = b.asHom.hom.app X) :
    a = b := by
  apply End.ext
  apply Hom.ext
  apply NatTrans.ext
  funext X
  apply (actionComponent.directSum k h).hom_ext
  intro o Z hz f
  exact (a.asHom.hom.naturality f).trans
    ((congrArg (· ≫ f) (eq o hz)).trans (b.asHom.hom.naturality f).symm)

/-- Acting by specified scalars on the components respects multiplication
of transformations (in composition order) as well as addition. -/
def orbitScalars : (O → k) →ₐ[k] End I := by
  let d := actionComponent.directSum k h
  let L : (O → k) →ₗ[k] End I := {
    toFun := fun f : O → k => d.scalarEnd (k := k) f
    map_add' := by
      intro f g
      apply idEnd_ext k h
      intro o X hx
      change (d.scalarEnd (f + g)).asHom.hom.app X =
        (d.scalarEnd f).asHom.hom.app X + (d.scalarEnd g).asHom.hom.app X
      rw [d.scalarEnd_app _ o hx, d.scalarEnd_app _ o hx, d.scalarEnd_app _ o hx,
        Pi.add_apply, add_smul]
    map_smul' := by
      intro r f
      apply idEnd_ext k h
      intro o X hx
      change (d.scalarEnd (r • f)).asHom.hom.app X = r • (d.scalarEnd f).asHom.hom.app X
      rw [d.scalarEnd_app _ o hx, d.scalarEnd_app _ o hx, Pi.smul_apply, smul_eq_mul, smul_smul] }
  refine AlgHom.ofLinearMap L ?_ ?_
  · apply idEnd_ext k h
    intro o X hx
    change (d.scalarEnd (1 : O → k)).asHom.hom.app X = 𝟙 X
    rw [d.scalarEnd_app _ o hx, Pi.one_apply, one_smul]
  · intro f g
    apply idEnd_ext k h
    intro o X hx
    change (d.scalarEnd (f * g)).asHom.hom.app X =
      (d.scalarEnd g).asHom.hom.app X ≫ (d.scalarEnd f).asHom.hom.app X
    erw [d.scalarEnd_app _ o hx, d.scalarEnd_app _ o hx, d.scalarEnd_app _ o hx,
      Pi.mul_apply, Linear.smul_comp, Category.id_comp, smul_smul, mul_comm]

theorem orbitScalars_app (f : O → k) (o : O) {X : M} (hx : actionComponent k h o X) :
    (orbitScalars k h f).asHom.hom.app X = f o • 𝟙 X :=
  (actionComponent.directSum k h).scalarEnd_app f o hx

/-- Distinct scalar assignments are distinguished on simple objects. -/
theorem orbitScalars_injective : Function.Injective (orbitScalars k h) := by
  intro f g e
  funext o
  induction o using Quotient.inductionOn with
  | _ i =>
    have hi : actionComponent k h (Quotient.mk _ i) i.rep := (simpleSupportIn_rep_iff _ _).mpr rfl
    apply smul_left_injective k (id_nonzero i.rep)
    dsimp only
    rw [← orbitScalars_app k h f _ hi, e, orbitScalars_app k h g _ hi]

/-- Over a split category, Schur's lemma supplies one scalar for each orbit,
and the same scalar acts on all the objects of that component. -/
theorem orbitScalars_surjective (split : IsSplit k M) : Function.Surjective (orbitScalars k h) := by
  intro a
  have ex (o : O) : ∃ r : k, ∀ {X : M}, actionComponent k h o X → a.asHom.hom.app X = r • 𝟙 X := by
    induction o using Quotient.inductionOn with
    | _ i =>
      obtain ⟨r, hr⟩ := (split i.rep).surjective (End.of (a.asHom.hom.app i.rep))
      have eq : a.asHom.hom.app i.rep = r • 𝟙 i.rep := by
        rw [Algebra.algebraMap_eq_smul_one] at hr
        exact congrArg End.asHom hr.symm
      exact ⟨r, fun {_} hx => scalar_of_orbit a h eq hx⟩
  choose f hf using ex
  refine ⟨f, idEnd_ext k h ?_⟩
  intro o X hx
  exact (orbitScalars_app k h f o hx).trans (hf o hx).symm

/-- Over any splitting field, module endomorphisms of the identity form
the algebra of functions on the simple orbits. -/
def idEndEquivOfSplit (split : IsSplit k M) : End I ≃ₐ[k] (O → k) :=
  (AlgEquiv.ofBijective (orbitScalars k h)
    ⟨orbitScalars_injective k h, orbitScalars_surjective k h split⟩).symm

variable [IsAlgClosed k]

/-- The orbit description over the algebraically closed field of EGNO. -/
def idEndEquiv : End I ≃ₐ[k] (O → k) :=
  idEndEquivOfSplit k h (split_of_isAlgClosed M k)

theorem idEndEquiv_symm_app (f : O → k) (o : O) {X : M} (hx : actionComponent k h o X) :
    ((idEndEquiv k h).symm f).asHom.hom.app X = f o • 𝟙 X :=
  orbitScalars_app k h f o hx

theorem idEndEquiv_app (a : End I) (o : O) {X : M} (hx : actionComponent k h o X) :
    a.asHom.hom.app X = idEndEquiv k h a o • 𝟙 X := by
  simpa only [AlgEquiv.symm_apply_apply] using idEndEquiv_symm_app k h (idEndEquiv k h a) o hx

end ModuleFunctor

namespace DualModuleCategory

local notation "D" => DualModuleCategory C M k
local notation "O" => ActionOrbit k h

/-- The dual tensor order does not reverse composition of morphisms.
The full subcategory defining the dual retains all module transformations. -/
def unitEndForget : End (𝟙_ D) ≃ₐ[k] End (ModuleFunctor.id C M) where
  toFun a := End.of a.asHom.unmop.hom
  invFun b := End.of ((rightExactModuleFunctor C M M k).homMk b.asHom).mop
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_mul' _ _ := rfl
  commutes' _ := rfl

variable [IsAlgClosed k]

/-- EGNO 7.12.6. Endomorphisms of the unit of the dual category are
precisely the scalar functions on the orbits of simple objects. -/
def unitEndEquiv : End (𝟙_ D) ≃ₐ[k] (O → k) :=
  (unitEndForget k (C := C) (M := M)).trans (ModuleFunctor.idEndEquiv k h)

theorem unitEndEquiv_app (a : End (𝟙_ D)) (o : O) {X : M} (hx : actionComponent k h o X) :
    a.asHom.unmop.hom.hom.app X = unitEndEquiv k h a o • 𝟙 X :=
  ModuleFunctor.idEndEquiv_app k h (unitEndForget k a) o hx

theorem unitEndEquiv_symm_app (f : O → k) (o : O) {X : M} (hx : actionComponent k h o X) :
    ((unitEndEquiv k h).symm f).asHom.unmop.hom.hom.app X = f o • 𝟙 X :=
  ModuleFunctor.idEndEquiv_symm_app k h f o hx

end DualModuleCategory
end CatLib
