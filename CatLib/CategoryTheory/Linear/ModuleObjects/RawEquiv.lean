/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-25 11:35:34 +08:00
-/
module

public import CatLib.CategoryTheory.Linear.ModuleObjects.Recover

/-! # The underlying endomorphism algebra for finite projective coefficients

Before taking equivariant maps in the target, the whole tensor product
acts, even over noncommutative coefficients.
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
variable (F : C ⥤ D) [F.Additive] [F.Linear k]

theorem recover_representation (x : K ⊗[k] End F) :
    p.recover F (ModuleObjects.representation k K F x) = x := by
  induction x using TensorProduct.inductionOn with
  | tmul a t => exact p.recover_tmul a t
  | add x y hx hy => rw [map_add, map_add, hx, hy]

/-- Expansion of any transformation into its coefficients at the free objects. -/
theorem reconstruct (s : End (underlying k K F)) (M : ModuleObjects k K C) :
    ∑ i, (p.entry s (p.coord i)).asHom.app M.obj ≫ F.map (M.ρ (p.vector i)).asHom =
      s.asHom.app M := by
  have h := p.columnAt_induce s M (𝟙 M.obj)
  rw [F.map_id, id_comp] at h
  refine Eq.trans ?_ h
  rw [← comp_id (p.columnAt s M.obj), ← p.image_resolution F M.obj,
    Preadditive.comp_sum, Preadditive.sum_comp]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [entry_app, assoc, assoc, assoc, ← F.map_comp (p.ι _ _), p.ι_induce, id_comp]

theorem representation_recover (s : End (underlying k K F)) :
    ModuleObjects.representation k K F (p.recover F s) = s := by
  apply End.ext
  apply NatTrans.ext
  funext M
  simp only [recover_apply, map_sum, End.sum_asHom, NatTrans.app_sum, representation_tmul]
  exact p.reconstruct F s M

/-- The inverse is given explicitly by the finite decomposition of the identity. -/
def underlyingEquiv : K ⊗[k] End F ≃ₐ[k] End (underlying k K F) where
  __ := ModuleObjects.representation k K F
  invFun := p.recover F
  left_inv := p.recover_representation F
  right_inv := p.representation_recover F

end DualFamily

end CatLib.ModuleObjects
