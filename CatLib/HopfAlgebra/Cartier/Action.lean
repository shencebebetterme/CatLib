/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-11 20:17:21 +08:00
-/
module

public import CatLib.HopfAlgebra.EnvelopingInjection
public import Mathlib.Algebra.Ring.Action.ConjAct
public import Mathlib.RingTheory.HopfAlgebra.GroupLike

/-! # Conjugation on the primitive Lie algebra (EGNO 5.10.2)

Every grouplike element is a unit. Its conjugation action restricts to
a Lie automorphism of the primitives and extends to their enveloping
algebra by the universal property. The action is defined without any
characteristic, cocommutativity or dimension hypothesis.
-/

@[expose] public section
noncomputable section
namespace CatLib.Cartier

open Bialgebra Coalgebra UniversalEnvelopingAlgebra
attribute [local instance 100] LieRing.ofAssociativeRing
set_option backward.isDefEq.respectTransparency false

variable {k H : Type*} [CommRing k] [Ring H] [HopfAlgebra k H]

local notation "G" => GroupLike k H
local notation "P" => primitiveLieSubalgebra k H
local notation "U" => UniversalEnvelopingAlgebra k P

/-- Conjugation by a grouplike element, as an automorphism of the ambient algebra. -/
def conjugation (g : G) : H ≃ₐ[k] H :=
  MulSemiringAction.toAlgEquiv k H (ConjAct.toConjAct (GroupLike.toUnits k g))

theorem conjugation_apply (g : G) (x : H) :
    conjugation g x = g.val * x * g⁻¹.val := rfl

@[simp] theorem conjugation_one (x : H) : conjugation (1 : G) x = x := by
  rw [conjugation_apply, inv_one, GroupLike.val_one, one_mul, mul_one]

theorem conjugation_mul (g h : G) (x : H) :
    conjugation (g * h) x = conjugation g (conjugation h x) := by
  simp only [conjugation_apply, mul_inv_rev, GroupLike.val_mul, mul_assoc]

/-- Both tensor components of the coproduct are conjugated simultaneously. -/
theorem isPrimitiveElem_conjugation (g : G) {x : H} (hx : IsPrimitiveElem k x) :
    IsPrimitiveElem k (conjugation g x) := by
  rw [isPrimitiveElem_iff_comul_eq_tmul_add_tmul, conjugation_apply,
    Bialgebra.comul_mul, Bialgebra.comul_mul, g.isGroupLikeElem_val.comul_eq_tmul_self,
    g⁻¹.isGroupLikeElem_val.comul_eq_tmul_self, hx.comul_eq_tmul_add_tmul, mul_add, add_mul]
  simp only [Algebra.TensorProduct.tmul_mul_tmul, mul_one, GroupLike.val_inv,
    g.isGroupLikeElem_val.mul_antipode_cancel]

/-- Conjugation restricts to the primitive Lie algebra. -/
def primitiveAction (g : G) : P ≃ₗ⁅k⁆ P where
  toLinearMap := ((conjugation g).toLinearMap.comp (primitiveLieSubalgebra k H).toSubmodule.subtype).codRestrict
    (primitiveLieSubalgebra k H).toSubmodule (fun x => isPrimitiveElem_conjugation g x.property)
  map_lie' {x y} := Subtype.ext ((conjugation g).toLieEquiv.map_lie x.val y.val)
  invFun x := ⟨conjugation g⁻¹ x.val, isPrimitiveElem_conjugation g⁻¹ x.property⟩
  left_inv x := by
    apply Subtype.ext
    change conjugation g⁻¹ (conjugation g x.val) = x.val
    rw [← conjugation_mul, inv_mul_cancel, conjugation_one]
  right_inv x := by
    apply Subtype.ext
    change conjugation g (conjugation g⁻¹ x.val) = x.val
    rw [← conjugation_mul, mul_inv_cancel, conjugation_one]

theorem primitiveAction_val (g : G) (x : P) :
    (primitiveAction g x).val = g.val * x.val * g⁻¹.val := rfl

@[simp] theorem primitiveAction_one (x : P) : primitiveAction (1 : G) x = x :=
  Subtype.ext (conjugation_one x.val)

theorem primitiveAction_mul (g h : G) (x : P) :
    primitiveAction (g * h) x = primitiveAction g (primitiveAction h x) :=
  Subtype.ext (conjugation_mul g h x.val)

/-- Extend the action on Lie generators to a bialgebra map on the enveloping algebra. -/
def envelopingAction (g : G) : U →ₐc[k] U :=
  liftPrimitive k ((ι k).comp (primitiveAction g).toLieHom)
    (fun x => isPrimitiveElem_ι k (primitiveAction g x))

@[simp] theorem envelopingAction_ι (g : G) (x : P) :
    envelopingAction g (ι k x) = ι k (primitiveAction g x) :=
  lift_ι_apply k ((ι k).comp (primitiveAction g).toLieHom) x

@[simp] theorem envelopingAction_one (x : U) : envelopingAction (1 : G) x = x := by
  have h : (envelopingAction (1 : G)).toAlgHom = AlgHom.id k U := by
    apply algHom_ext_ι k
    intro a
    change envelopingAction (1 : G) (ι k a) = ι k a
    rw [envelopingAction_ι, primitiveAction_one]
  exact DFunLike.congr_fun h x

theorem envelopingAction_mul (g h : G) (x : U) :
    envelopingAction (g * h) x = envelopingAction g (envelopingAction h x) := by
  have he : (envelopingAction (g * h)).toAlgHom =
      (envelopingAction g).toAlgHom.comp (envelopingAction h).toAlgHom := by
    apply algHom_ext_ι k
    intro a
    change envelopingAction (g * h) (ι k a) = envelopingAction g (envelopingAction h (ι k a))
    rw [envelopingAction_ι, primitiveAction_mul, envelopingAction_ι, envelopingAction_ι]
  exact DFunLike.congr_fun he x

/-- The grouplikes act on the enveloping algebra by algebra automorphisms. -/
scoped instance : MulSemiringAction G U where
  smul g x := envelopingAction g x
  one_smul := envelopingAction_one
  mul_smul := envelopingAction_mul
  smul_zero g := map_zero (envelopingAction g)
  smul_add g := map_add (envelopingAction g)
  smul_one g := map_one (envelopingAction g)
  smul_mul g := map_mul (envelopingAction g)

scoped instance : SMulCommClass G k U where
  smul_comm g r x := map_smul (envelopingAction g) r x

@[simp] theorem smul_ι (g : G) (x : P) : g • ι k x = ι k (primitiveAction g x) :=
  envelopingAction_ι g x

/-- The canonical map to H intertwines the lifted action with conjugation. -/
theorem map_action (g : G) (x : U) :
    primitiveEnvelopingMap k H (g • x) = conjugation g (primitiveEnvelopingMap k H x) := by
  have he : (primitiveEnvelopingMap k H).toAlgHom.comp (envelopingAction g).toAlgHom =
      (conjugation g).toAlgHom.comp (primitiveEnvelopingMap k H).toAlgHom := by
    apply algHom_ext_ι k
    intro a
    change primitiveEnvelopingMap k H (envelopingAction g (ι k a)) =
      conjugation g (primitiveEnvelopingMap k H (ι k a))
    rw [envelopingAction_ι, primitiveEnvelopingMap_ι, primitiveEnvelopingMap_ι]
    rfl
  exact DFunLike.congr_fun he x

/-- The cross relation used to map the skew group algebra into H. -/
theorem action_mul (g : G) (x : U) :
    primitiveEnvelopingMap k H (g • x) * g.val = g.val * primitiveEnvelopingMap k H x := by
  rw [map_action, conjugation_apply, mul_assoc, GroupLike.val_inv,
    g.isGroupLikeElem_val.antipode_mul_cancel, mul_one]

end CatLib.Cartier
