/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-12 01:54:38 +08:00
-/
module

public import CatLib.HopfAlgebra.ModuleRep.CrossingHexagons

/-! # The braided category of modules of a quasitriangular Hopf algebra -/

@[expose] public section
noncomputable section
namespace CatLib.ModuleRep
open CategoryTheory MonoidalCategory TensorProduct TensorLeg
set_option backward.isDefEq.respectTransparency false
open scoped TensorProduct
universe u v
variable {k : Type u} {H : Type v} [Field k] [Ring H] [HopfAlgebra k H]
    (q : QuasitriangularStructure k H)

local notation "σ" => Algebra.TensorProduct.comm k H H
local notation "Δ" => Bialgebra.comulAlgHom k H

/-- The map flip ∘ R is an isomorphism of H-modules. -/
def braidingIso (X Y : ModuleRep k H) : X ⊗ Y ≅ Y ⊗ X :=
  isoMk ((tensorActionEquiv q.R X Y).trans (TensorProduct.comm k X.V Y.V)).toModuleIso fun a t => by
    change TensorProduct.comm k X.V Y.V (X.tensorAction Y q.R.val (X.tensorAction Y ((Δ) a) t)) =
      Y.tensorAction X ((Δ) a) (TensorProduct.comm k X.V Y.V (X.tensorAction Y q.R.val t))
    have e := congrArg (fun z => X.tensorAction Y z t) (q.R_mul_delta a)
    simp only [map_mul, Module.End.mul_apply] at e
    rw [e, swap_action]
    exact congrArg (fun z => Y.tensorAction X z _) ((σ).symm_apply_apply ((Δ) a))

/-- The universal R-matrix gives a braiding on all modules. -/
@[instance_reducible] def braidedCategory : BraidedCategory (ModuleRep k H) where
  braiding := braidingIso q
  braiding_naturality_left f Y := hom_ext (ModuleCat.hom_ext (cross_natural q.R.val f (𝟙 Y)))
  braiding_naturality_right X {_ _} f := hom_ext (ModuleCat.hom_ext (cross_natural q.R.val (𝟙 X) f))
  hexagon_forward X Y Z := by
    apply hom_ext
    apply ModuleCat.hom_ext
    refine TensorProduct.ext_threefold fun x y z => ?_
    change rotateLeft X Y Z (X.tensorAction (tensor Y Z) q.R.val (x ⊗ₜ[k] (y ⊗ₜ[k] z))) = _
    rw [tensorAction_deltaLast, q.delta_last]
    exact (cross_forward X Y Z q.R.val q.R.val x y z).symm
  hexagon_reverse X Y Z := by
    apply hom_ext
    apply ModuleCat.hom_ext
    refine TensorProduct.ext_threefold' fun x y z => ?_
    have e := tensorAction_deltaFirst X Y Z q.R.val (x ⊗ₜ[k] y ⊗ₜ[k] z)
    rw [q.delta_first] at e
    refine Eq.trans ?_ (cross_reverse X Y Z q.R.val q.R.val x y z).symm
    refine Eq.trans ?_ (congrArg (rotateRight X Y Z) e)
    change _ = (TensorProduct.assoc k Z.V X.V Y.V).symm
      (TensorProduct.comm k (X.V ⊗[k] Y.V) Z.V ((TensorProduct.assoc k X.V Y.V Z.V).symm
        (TensorProduct.assoc k X.V Y.V Z.V _)))
    rw [LinearEquiv.symm_apply_apply]
    rfl

end CatLib.ModuleRep
