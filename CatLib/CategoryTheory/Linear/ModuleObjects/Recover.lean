/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-25 11:34:05 +08:00
-/
module

public import CatLib.CategoryTheory.Linear.ModuleObjects.Entry

/-! # Reconstruction from the unit column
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

namespace DualFamily
variable (p : DualFamily k K) [HasFiniteBiproducts C] [HasCokernels C] {X Y Z : C}
variable {F : C ⥤ D} [F.Additive] [F.Linear k]

def entryMap (F : C ⥤ D) [F.Additive] [F.Linear k] (l : K →ₗ[k] k) :
    End (underlying k K F) →ₗ[k] End F where
  toFun s := p.entry s l
  map_add' s t := by
    apply End.ext
    apply NatTrans.ext
    funext X
    simp only [entry_app, columnAt, End.add_asHom, NatTrans.app_add,
      Preadditive.comp_add, Preadditive.add_comp]
  map_smul' r s := by
    apply End.ext
    apply NatTrans.ext
    funext X
    simp only [entry_app, columnAt, End.smul_asHom, NatTrans.app_smul, Linear.comp_smul,
      Linear.smul_comp, RingHom.id_apply]

/-- Expand the column of the transformation into coefficients. -/
def recover (F : C ⥤ D) [F.Additive] [F.Linear k] :
    End (underlying k K F) →ₗ[k] K ⊗[k] End F :=
  ∑ i, (TensorProduct.mk k K (End F) (p.vector i)).comp (p.entryMap F (p.coord i))

theorem recover_apply (s : End (underlying k K F)) :
    p.recover F s = ∑ i, p.vector i ⊗ₜ[k] p.entry s (p.coord i) := by
  rw [recover, LinearMap.sum_apply]
  rfl

theorem entry_tmul (a : K) (s : End F) (l : K →ₗ[k] k) :
    p.entry (ModuleObjects.representation k K F (a ⊗ₜ[k] s)) l = l a • s := by
  apply End.ext
  apply NatTrans.ext
  funext X
  rw [entry_app, columnAt, representation_tmul]
  change (F.map (p.ι X 1) ≫ s.asHom.app (p.obj X) ≫ F.map (p.left X a)) ≫
    F.map (p.π X l) = l a • s.asHom.app X
  rw [s.asHom.naturality_assoc, assoc, assoc, ← F.map_comp_assoc, ι_left, mul_one,
    ← F.map_comp, ι_π, F.map_smul, F.map_id, Linear.comp_smul, comp_id]

theorem recover_tmul (a : K) (s : End F) :
    p.recover F (ModuleObjects.representation k K F (a ⊗ₜ[k] s)) = a ⊗ₜ[k] s := by
  rw [recover_apply]
  simp_rw [entry_tmul, ← TensorProduct.smul_tmul, ← TensorProduct.sum_tmul, p.total]

end DualFamily

end CatLib.ModuleObjects
