/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-12 01:55:30 +08:00
-/
module

public import CatLib.HopfAlgebra.ModuleRep.TensorLegs
public import CatLib.HopfAlgebra.Quantum.TwistedQuasitriangular

/-! # The monoidal equivalence on all modules induced by a twist -/

@[expose] public section
noncomputable section
namespace CatLib.ModuleRep
open CategoryTheory MonoidalCategory TensorLeg TwistedBy
open scoped TensorProduct
set_option backward.isDefEq.respectTransparency false
universe u v
variable {k : Type u} {H : Type v} [Field k] [Ring H] [Bialgebra k H]
variable (J : (H ⊗[k] H)ˣ)
local notation "Δ" => Bialgebra.comulAlgHom k H

/-- Twisting leaves every underlying action and every intertwiner unchanged. -/
def retagEquivalence : ModuleRep k H ≌ ModuleRep k (TwistedBy J) :=
  CategoryTheory.Equivalence.refl

local notation "F" => CategoryTheory.Equivalence.functor (retagEquivalence J)

variable (hJ : IsBialgebraTwist k J)

def twistTensorIso (X Y : ModuleRep k H) :
    letI := bialgebra J hJ
    (F).obj X ⊗ (F).obj Y ≅ (F).obj (X ⊗ Y) := by
  letI := bialgebra J hJ
  apply isoMk (tensorActionEquiv J X Y).toModuleIso
  intro a t
  change X.tensorAction Y J.val (X.tensorAction Y (conjugateDelta (Δ) J a) t) =
    X.tensorAction Y ((Δ) a) (X.tensorAction Y J.val t)
  have eq : J.val * conjugateDelta (Δ) J a = (Δ) a * J.val := by
    simp [conjugateDelta_apply, ← mul_assoc]
  simpa only [map_mul, Module.End.mul_apply] using congrArg (fun z => (X.tensorAction Y z) t) eq

include hJ in
theorem unit_left_action (X : ModuleRep k H) :
    (unit k H).tensorAction X J.val = 1 := by
  refine TensorProduct.ext' fun (r : k) (x : X.V) => ?_
  have h : (Coalgebra.counit (R := k)).rTensor H J.val = (1 : k) ⊗ₜ[k] (1 : H) :=
    (TensorProduct.lid k H).injective (hJ.counit_left.trans (one_smul k (1 : H)).symm)
  rw [tensorAction_apply_tmul, eval_unit, ← LinearMap.map_rTensor, h, TensorProduct.map_tmul]
  simp
  exact congrArg (fun c : k => c ⊗ₜ[k] x) (one_mul r)

include hJ in
theorem unit_right_action (X : ModuleRep k H) :
    X.tensorAction (unit k H) J.val = 1 := by
  refine TensorProduct.ext' fun (x : X.V) (r : k) => ?_
  have h : (Coalgebra.counit (R := k)).lTensor H J.val = (1 : H) ⊗ₜ[k] (1 : k) :=
    (TensorProduct.rid k H).injective (hJ.counit_right.trans (one_smul k (1 : H)).symm)
  rw [tensorAction_apply_tmul, eval_unit, ← LinearMap.map_lTensor, h, TensorProduct.map_tmul]
  simp
  exact congrArg (fun c : k => x ⊗ₜ[k] c) (one_mul r)

include hJ in
theorem tensorator_assoc (X Y Z : ModuleRep k H) (t : X.V ⊗[k] Y.V ⊗[k] Z.V) :
    TensorProduct.assoc k X.V Y.V Z.V
      ((tensor X Y).tensorAction Z J.val ((X.tensorAction Y J.val).rTensor Z.V t)) =
    X.tensorAction (tensor Y Z) J.val
      ((Y.tensorAction Z J.val).lTensor X.V (TensorProduct.assoc k X.V Y.V Z.V t)) := by
  rw [tensorAction_deltaFirst, tensorAction_firstTwo, tensorAction_deltaLast, tensorAction_lastTwo]
  simpa only [map_mul, Module.End.mul_apply] using
    congrArg (fun p => tripleAction X Y Z p (TensorProduct.assoc k X.V Y.V Z.V t)) (cocycle_legs hJ)

/-- The identity equivalence with tensorator given by the action of J. -/
@[instance_reducible] def twistMonoidal :
    letI := bialgebra J hJ
    (F).Monoidal := by
  letI := bialgebra J hJ
  exact Functor.CoreMonoidal.toMonoidal {
    εIso := Iso.refl _
    μIso := twistTensorIso J hJ
    μIso_hom_natural_left := fun f Y =>
      hom_ext (ModuleCat.hom_ext (tensorAction_naturality J.val f (𝟙 Y)))
    μIso_hom_natural_right := fun X f =>
      hom_ext (ModuleCat.hom_ext (tensorAction_naturality J.val (𝟙 X) f))
    associativity := fun X Y Z => hom_ext (ModuleCat.hom_ext (LinearMap.ext (tensorator_assoc J hJ X Y Z)))
    left_unitality := fun X => by
      apply hom_ext
      refine ModuleCat.hom_ext (TensorProduct.ext' fun (r : k) (x : X.V) => ?_)
      change TensorProduct.lid k X.V (r ⊗ₜ[k] x) =
        TensorProduct.lid k X.V ((unit k H).tensorAction X J.val (r ⊗ₜ[k] x))
      rw [unit_left_action J hJ]
      rfl
    right_unitality := fun X => by
      apply hom_ext
      refine ModuleCat.hom_ext (TensorProduct.ext' fun (x : X.V) (r : k) => ?_)
      change TensorProduct.rid k X.V (x ⊗ₜ[k] r) =
        TensorProduct.rid k X.V (X.tensorAction (unit k H) J.val (x ⊗ₜ[k] r))
      rw [unit_right_action J hJ]
      rfl }

end CatLib.ModuleRep
