/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-11 20:34:45 +08:00
-/
module

public import CatLib.HopfAlgebra.QuasiRep.Associator

/-! # Naturality and the triangle axiom for quasi-bialgebra modules

The triangle is EGNO (5.24), applied to the middle representation on the
ground field. Naturality uses only the fact that the maps intertwine actions.
-/

@[expose] public section
noncomputable section
namespace CatLib.QuasiBialgebra

open CategoryTheory MonoidalCategory
open scoped TensorProduct
universe u v
variable {k : Type u} {H : Type v} [Field k] [Ring H] [Algebra k H]
    (Q : QuasiBialgebra k H)

set_option backward.isDefEq.respectTransparency false

local notation "T₃" => H ⊗[k] (H ⊗[k] H)

theorem associatorIso_naturality {X Y Z X' Y' Z' : FiniteModuleRep k H}
    (f : X ⟶ X') (g : Y ⟶ Y') (h : Z ⟶ Z') :
    Q.tensorMap (Q.tensorMap f g) h ≫ (Q.associatorIso X' Y' Z').hom =
      (Q.associatorIso X Y Z).hom ≫ Q.tensorMap f (Q.tensorMap g h) := by
  refine FiniteModuleRep.hom_ext (ModuleCat.hom_ext ?_)
  refine TensorProduct.ext_threefold fun (x : X.V) (y : Y.V) (z : Z.V) => ?_
  change Q.associatorEquiv X' Y' Z' (f.hom.hom x ⊗ₜ[k] g.hom.hom y ⊗ₜ[k] h.hom.hom z) =
    TensorProduct.map f.hom.hom (TensorProduct.map g.hom.hom h.hom.hom)
      (Q.associatorEquiv X Y Z (x ⊗ₜ[k] y ⊗ₜ[k] z))
  rw [associatorEquiv_apply, associatorEquiv_apply, TensorProduct.map_map,
    ← TensorProduct.map_comp, FiniteModuleRep.eval_map, FiniteModuleRep.eval_map,
    FiniteModuleRep.eval_map]

variable (X Y : FiniteModuleRep k H)

private theorem contract_middle (x : X.V) (r : k) (y : Y.V) (p : T₃) :
    ((TensorProduct.lid k Y.V).toLinearMap.lTensor X.V)
      (TensorProduct.map (X.eval x) (TensorProduct.map (Q.unit.eval r) (Y.eval y)) p) =
    r • TensorProduct.map (X.eval x) (Y.eval y)
      ((((TensorProduct.lid k H).toLinearMap.comp (Q.counit.toLinearMap.rTensor H)).lTensor H) p) := by
  induction p using TensorProduct.inductionOn with
  | tmul a b =>
    induction b using TensorProduct.inductionOn with
    | tmul b c =>
      simp only [TensorProduct.map_tmul, LinearMap.lTensor_tmul, LinearMap.comp_apply,
        LinearMap.rTensor_tmul, LinearEquiv.coe_coe, TensorProduct.lid_tmul,
        FiniteModuleRep.eval_apply, unit_ρ_apply, AlgHom.toLinearMap_apply, map_smul,
        TensorProduct.tmul_smul, mul_smul, smul_comm (Q.counit b) r]
    | add b c hb hc => simp only [TensorProduct.tmul_add, map_add, smul_add, hb, hc]
  | add a b ha hb => simp only [map_add, smul_add, ha, hb]

/-- Normalizing the middle slot of Φ gives the triangle axiom for representations. -/
theorem associatorIso_triangle :
    (Q.associatorIso X Q.unit Y).hom ≫ Q.tensorMap (𝟙 X) (Q.leftUnitorIso Y).hom =
      Q.tensorMap (Q.rightUnitorIso X).hom (𝟙 Y) := by
  refine FiniteModuleRep.hom_ext (ModuleCat.hom_ext ?_)
  refine TensorProduct.ext_threefold fun (x : X.V) (r : k) (y : Y.V) => ?_
  change ((TensorProduct.lid k Y.V).toLinearMap.lTensor X.V)
    (Q.associatorEquiv X Q.unit Y (x ⊗ₜ[k] r ⊗ₜ[k] y)) = (r • x) ⊗ₜ[k] y
  rw [associatorEquiv_apply, contract_middle, Q.normalized, Algebra.TensorProduct.one_def,
    TensorProduct.map_tmul, TensorProduct.smul_tmul']
  simp

end CatLib.QuasiBialgebra
