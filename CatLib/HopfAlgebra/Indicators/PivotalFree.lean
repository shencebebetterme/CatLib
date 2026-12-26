/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-24 02:14:05 +08:00
-/
module
public import CatLib.HopfAlgebra.FiniteModuleRep.FiniteRigid

public import CatLib.HopfAlgebra.FiniteModuleRep.FreeAdjunction
public import CatLib.HopfAlgebra.Indicators.RegularDual
public import CatLib.TensorCategory.Pivotal.Cover.Lift

/-! # Lifting the free representation to the pivotal cover -/

@[expose] public section
noncomputable section
namespace CatLib.HopfIndicator.PivotalFree
open CategoryTheory MonoidalCategory FiniteModuleRep FusionCenter FusionCenter.PivotalPair
open Frobenius.PivotalTransport HopfAlgebra
open scoped TensorProduct
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000

universe u
variable {k H : Type u} [Field k] [Ring H] [HopfAlgebra k H] [FiniteDimensional k H]
local notation "V" => FiniteModuleRep k k
local notation "C" => FiniteModuleRep k H
local notation "U" => restrict k (Algebra.ofId k H)
local notation "L" => Sigma.snd (FreeAdjunction.adjunction k H)
local notation "S" => antipode k (A := H)

scoped instance monoidal : (restrict k (Algebra.ofId k H)).Monoidal :=
  restrictMonoidal k (Bialgebra.unitBialgHom k H)

omit [FiniteDimensional k H] in
theorem dual_inv (X : FiniteModuleRep k H) (p : Module.Dual k X.V) :
    (dualComparison (U) X).inv.hom.hom p = p := by
  apply LinearMap.ext
  intro x
  exact congrArg (fun f => f.hom.hom (p ⊗ₜ[k] x)) (comparison_cap (U) X)

omit [FiniteDimensional k H] in
theorem dual_hom (X : FiniteModuleRep k H) (p : Module.Dual k X.V) :
    (dualComparison (U) X).hom.hom.hom p = p := by
  rw [← dual_inv X ((dualComparison (U) X).hom.hom.hom p)]
  exact congrArg (fun f => f.hom.hom p) (dualComparison (U) X).hom_inv_id

omit [FiniteDimensional k H] in
theorem double (X : FiniteModuleRep k H) (q : Module.Dual k (Module.Dual k X.V)) :
    (doubleComparison (U) X).hom.hom.hom q = q := by
  change (rightAdjointMate (dualComparison (U) X).hom).hom.hom
    ((dualComparison (U) (Xᘁ : C)).inv.hom.hom q) = q
  rw [dual_inv]
  apply LinearMap.ext
  intro p
  exact (rightAdjointMate_apply (dualComparison (U) X).hom q p).trans (congrArg q (dual_hom X p))

omit [FiniteDimensional k H] in
theorem forget_value (X : PivotalPair (FiniteModuleRep k H)) (x : X.obj.V) :
    bidualAutomorphism (image (U) X).lift x = bidualAutomorphism X.lift x :=
  congrArg (Module.evalEquiv k X.obj.V).symm (double X.obj (X.lift.hom.hom.hom x))

omit [FiniteDimensional k H] in
theorem natural {X Y : PivotalPair (FiniteModuleRep k H)} (f : X ⟶ Y) (x : X.obj.V) :
    bidualAutomorphism Y.lift (f.val.hom.hom x) =
      f.val.hom.hom (bidualAutomorphism X.lift x) := by
  apply (Module.evalEquiv k Y.obj.V).injective
  have hy (w : Y.obj.V) : Module.evalEquiv k Y.obj.V (bidualAutomorphism Y.lift w) =
      Y.lift.hom.hom.hom w := (Module.evalEquiv k Y.obj.V).apply_symm_apply _
  have hx : Module.evalEquiv k X.obj.V (bidualAutomorphism X.lift x) =
      X.lift.hom.hom.hom x := (Module.evalEquiv k X.obj.V).apply_symm_apply _
  rw [hy]
  have h := congrArg (fun g => g.hom.hom x) f.property
  refine h.trans ?_
  apply LinearMap.ext
  intro p
  change Module.Dual k Y.obj.V at p
  change (show Module.Dual k (Module.Dual k Y.obj.V) from
    (rightAdjointMate (rightAdjointMate f.val)).hom.hom (X.lift.hom.hom.hom x)) p = _
  rw [← hx]
  exact (rightAdjointMate_apply (rightAdjointMate f.val) _ p).trans
    (rightAdjointMate_apply f.val p _)

attribute [local instance] CatLib.FiniteModuleRep.finiteRigid

variable (k H) in
def lifted := liftLeft (L)

variable (H) in
theorem generator (X : PivotalPair (FiniteModuleRep k k)) (x : X.obj.V) :
    bidualAutomorphism (induce (L) X).lift ((1 : H) ⊗ₜ[k] x) =
      (1 : H) ⊗ₜ[k] bidualAutomorphism X.lift x := by
  rw [← forget_value]
  exact natural ((lifted k H).2.unit.app X) x

variable (H) in
theorem value (X : PivotalPair (FiniteModuleRep k k)) (a : H) (x : X.obj.V) :
    bidualAutomorphism (induce (L) X).lift (a ⊗ₜ[k] x) =
      S (S a) ⊗ₜ[k] bidualAutomorphism X.lift x := by
  have e (b : H) (v : X.obj.V) :
      (induce (L) X).obj.ρ b ((1 : H) ⊗ₜ[k] v) = b ⊗ₜ[k] v := by
    exact (FreeAdjunction.action k H X.obj b 1 v).trans (by rw [mul_one])
  rw [← e a,bidualAutomorphism_comm,generator,e]

variable (k H) in
omit [FiniteDimensional k H] in
theorem unit_value (t : k) :
    bidualAutomorphism (𝟙_ (PivotalPair (FiniteModuleRep k H))).lift t = t := by
  let b : Module.End k k := bidualMap (doubleDualUnit («C» := FiniteModuleRep k H)).hom
  have tr : LinearMap.trace k k b = 1 := by
    have e := trace_bidualMap (doubleDualUnit («C» := FiniteModuleRep k H)).hom
    rw [leftQuantumTrace_doubleDualUnit] at e
    exact e.symm
  have he : b = b 1 • LinearMap.id := by
    ext
    simp
  have hb : b 1 = 1 := by
    rw [he,map_smul,LinearMap.trace_id,Module.finrank_self] at tr
    simpa using tr
  change b t = t
  rw [he,hb,one_smul,LinearMap.id_apply]

variable (k H) in
def regularIso : Regular.pair k H ≅ (lifted k H).1.obj (𝟙_ (PivotalPair (V))) := by
  let X := (𝟙_ (PivotalPair (V)))
  let e : (Regular.pair k H).obj ≅ (induce (L) X).obj :=
    FiniteModuleRep.isoMk (TensorProduct.rid k H).symm.toModuleIso (fun a x =>
      (FreeAdjunction.action k H X.obj a x (1 : k)).symm)
  refine PivotalPair.isoMk e (Regular.lift_test (X := Regular.pair k H)
    (Y := induce (L) X) e ?_)
  intro x
  change H at x
  change bidualAutomorphism (induce (L) X).lift (x ⊗ₜ[k] (1 : k)) =
    bidualAutomorphism (Regular.pair k H).lift x ⊗ₜ[k] (1 : k)
  rw [value H X x (1 : k),Regular.bidual_value,unit_value]

end CatLib.HopfIndicator.PivotalFree
