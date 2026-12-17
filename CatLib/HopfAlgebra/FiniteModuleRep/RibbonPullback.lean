/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-12 14:29:06 +08:00
-/
module

public import CatLib.HopfAlgebra.FiniteModuleRep.RibbonIsomorphism
public import CatLib.TensorCategory.Reconstruction.Invariance

/-! # Automorphisms recovered from tensor equivalences over vector spaces

A monoidal identification of the forgetful functors reconstructs a genuine
bialgebra automorphism. We use EGNO 5.2.3 in arbitrary algebra universes and
retain the intertwining equation, which will detect both R and the twist.
-/

@[expose] public section
noncomputable section
namespace CatLib.FiniteModuleRep
open CategoryTheory FiberEnd MonoidalCategory
open scoped TensorProduct
set_option backward.isDefEq.respectTransparency false
variable (k H : Type*) [Field k] [Ring H] [Bialgebra k H] [FiniteDimensional k H]
local notation "U" => forget k H
local notation "A" => endAlgEquivOfLarge k H

attribute [local instance] finiteAbelianOfLarge FiberEnd.bialgebra

/-- The regular representation identifies H with the reconstructed bialgebra,
also when H is larger than the universe of its representation spaces. -/
def endBialgEquivOfLarge : H ≃ₐc[k] End (U) := by
  refine BialgEquiv.ofAlgEquiv (A) (AlgHom.ext fun a => ?_) (AlgHom.ext fun a => ?_)
  · change (((A) a).asHom.app (unit k H)).hom (1 : k) = Coalgebra.counit (R := k) a
    rw [endAlgEquivOfLarge_apply, unit_ρ_apply, mul_one]
  · change TensorProduct.map (A).toLinearMap (A).toLinearMap (Coalgebra.comul (R := k) a) =
      FiberEnd.comul k U ((A) a)
    refine tensor₂_ext k U fun X Y x y => ?_
    rw [comul_apply, TensorProduct.map_map, endEvaluation_comp_endAlgEquivOfLarge,
      endEvaluation_comp_endAlgEquivOfLarge]
    exact (tensor_ρ_apply_tmul X Y a x y).symm.trans
      (endAlgEquivOfLarge_apply k H a (tensor X Y) (x ⊗ₜ[k] y)).symm

variable (E : FiniteModuleRep k H ≌ FiniteModuleRep k H) [E.functor.Monoidal]
    (i : forget k H ≅ E.functor ⋙ forget k H) [i.hom.IsMonoidal]

/-- Pull back an action along a fiber-preserving tensor equivalence. -/
def pullbackAut : H ≃ₐc[k] H :=
  (endBialgEquivOfLarge k H).trans ((pullbackBialgEquiv k U U E i).trans
    (endBialgEquivOfLarge k H).symm)

/-- The given fiber isomorphism intertwines the pulled-back action. -/
theorem pullbackAut_apply (a : H) (X : FiniteModuleRep k H) (x : X.V) :
    (i.hom.app X).hom (X.ρ (pullbackAut k H E i a) x) =
      (E.functor.obj X).ρ a ((i.hom.app X).hom x) := by
  have he : (A) (pullbackAut k H E i a) = pullback k U U E i ((A) a) :=
    (A).apply_symm_apply _
  rw [← endAlgEquivOfLarge_apply, he, ← endAlgEquivOfLarge_apply k H a]
  exact congrArg (fun f => ModuleCat.Hom.hom f x)
    (pullback_intertwine k U U E i ((A) a) X)

/-- The corresponding intertwining identity on two fibers. -/
theorem pullbackAut_tensor (t : H ⊗[k] H) (X Y : FiniteModuleRep k H) (z : X.V ⊗[k] Y.V) :
    let e := (pullbackAut k H E i).toAlgEquiv.toLinearMap
    (i.hom.app X ⊗ₘ i.hom.app Y).hom (X.tensorAction Y (TensorProduct.map e e t) z) =
      (E.functor.obj X).tensorAction (E.functor.obj Y) t ((i.hom.app X ⊗ₘ i.hom.app Y).hom z) := by
  dsimp only
  induction t using TensorProduct.inductionOn with
  | add _ _ ha hb => simp only [map_add, LinearMap.add_apply, ha, hb]
  | tmul a b =>
    rw [TensorProduct.map_tmul, tensorAction_tmul, tensorAction_tmul]
    induction z using TensorProduct.inductionOn with
    | add _ _ ha hb => simp only [map_add, ha, hb]
    | tmul x y =>
      rw [TensorProduct.map_tmul]
      exact congrArg₂ (fun u v => u ⊗ₜ[k] v) (pullbackAut_apply k H E i a X x)
        (pullbackAut_apply k H E i b Y y)

end CatLib.FiniteModuleRep
