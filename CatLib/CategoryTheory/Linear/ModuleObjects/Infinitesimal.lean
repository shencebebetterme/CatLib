/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-25 11:44:45 +08:00
-/
module

public import CatLib.CategoryTheory.Linear.ModuleObjects.DualNumbers
public import CatLib.CategoryTheory.Linear.ModuleObjects.Projective

/-! # The infinitesimal lift of a linear functor in degree one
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

open scoped DualNumber CatLib.ModuleObjects.Dual

variable (k) (F : C ⥤ D) [F.Additive] [F.Linear k] [HasFiniteBiproducts C] [HasCokernels C]

/-- Endomorphisms of the induced functor over the dual numbers. -/
def infinitesimalEquiv : (End F)[ε] ≃ₐ[k] End (lift k k[ε] F) :=
  (Dual.tensorEquiv k _).trans (projectiveEquiv k k[ε] F)

theorem infinitesimalEquiv_app (x : (End F)[ε]) (X : ModuleObjects k k[ε] C) :
    hom ((infinitesimalEquiv k F x).asHom.app X) =
      x.fst.asHom.app X.obj + x.snd.asHom.app X.obj ≫ F.map (X.ρ ε).asHom := by
  change hom ((scalarChange k k[ε] F (Dual.toTensor k _ x)).asHom.app X) = _
  rw [Dual.toTensor_apply, map_add, End.add_asHom, NatTrans.app_add, hom_add,
    scalarChange_app, scalarChange_app, map_one, End.one_asHom, F.map_id, comp_id]

end CatLib.ModuleObjects
