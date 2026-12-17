/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-14 19:29:55 +08:00
-/
module

public import CatLib.Modular.WZW.WeightPivotal
public import CatLib.FusionCategory.Center.TransferMonodromy

/-! # Partial pivotal trace on weight modules

After projecting a vector to one weight on the open strand, the
partial trace only needs the corresponding projected matrix elements.
The closed strand contributes its pivot eigenvalue on each basis vector.
-/

@[expose] public section
noncomputable section
namespace CatLib.WZW
open CategoryTheory MonoidalCategory QuantumGroup.Lusztig FusionCenter
open scoped TensorProduct Classical
set_option backward.isDefEq.respectTransparency false

namespace Partial
variable {U V W : Type} [AddCommGroup U] [AddCommGroup V] [AddCommGroup W]
  [Module ℂ U] [Module ℂ V] [Module ℂ W]
  (cap : V ⊗[ℂ] W →ₗ[ℂ] ℂ)

def close (v : W) (z : U ⊗[ℂ] V) : U :=
  TensorProduct.rid ℂ U (cap.lTensor U (TensorProduct.assoc ℂ U V W (z ⊗ₜ[ℂ] v)))

theorem close_tmul (v : W) (x : U) (y : V) :
    close cap v (x ⊗ₜ[ℂ] y) = cap (y ⊗ₜ[ℂ] v) • x := by
  rw [close, TensorProduct.assoc_tmul, LinearMap.lTensor_tmul, TensorProduct.rid_tmul]

theorem close_map (P : Module.End ℂ U) (v : W) (z : U ⊗[ℂ] V) :
    P (close cap v z) = close cap v (P.rTensor V z) := by
  induction z using TensorProduct.inductionOn with
  | tmul x y => rw [close_tmul, map_smul, LinearMap.rTensor_tmul, close_tmul]
  | add x y hx hy =>
    have e (u u' : U ⊗[ℂ] V) : close cap v (u+u') = close cap v u + close cap v u' := by
      simp only [close, TensorProduct.add_tmul, map_add]
    rw [e, map_add, map_add, e, hx, hy]

theorem close_smul (r : ℂ) (v : W) (z : U ⊗[ℂ] V) :
    close cap v (r • z) = r • close cap v z := by
  rw [close, ← TensorProduct.smul_tmul', map_smul, map_smul, map_smul, close]

end Partial

namespace DynkinType
variable {t : DynkinType} {k : ℕ} {X Y : t.WeightModules k}
local notation "p" => t.weightPivotal k

theorem pivotalCap_basis [Fintype Y.Index] (i : Y.Index) :
    (pivotalCap (p) Y).val.hom.hom (Y.p.basis i ⊗ₜ[ℂ] Y.p.basis.dualBasis i) =
      t.pivotPhase k (Y.p.degree i) := by
  change _root_.contractLeft ℂ (Module.Dual ℂ Y.obj.V)
    (TensorProduct.map ((p).iso.hom.app Y).val.hom.hom (LinearMap.id : Module.End ℂ (Yᘁ).obj.V)
      (Y.p.basis i ⊗ₜ[ℂ] Y.p.basis.dualBasis i)) = _
  rw [TensorProduct.map_tmul]
  change Y.p.basis.dualBasis i (Y.obj.ρ (t.pivot k).val (Y.p.basis i)) = _
  rw [t.pivot_action k (Y.p.toral i), map_smul, Module.Basis.dualBasis_apply]
  simp

theorem partial_apply [Fintype Y.Index] (f : X ⊗ Y ⟶ X ⊗ Y) (x : X.obj.V) :
    (pivotalPartialRight (p) f).val.hom.hom x =
      ∑ i, Partial.close (U := X.obj.V) (V := Y.obj.V) (W := Module.Dual ℂ Y.obj.V)
        (show Y.obj.V ⊗[ℂ] Module.Dual ℂ Y.obj.V →ₗ[ℂ] ℂ from (pivotalCap (p) Y).val.hom.hom) (Y.p.basis.dualBasis i)
        (f.val.hom.hom (x ⊗ₜ[ℂ] Y.p.basis i)) := by
  let cap : Y.obj.V ⊗[ℂ] Module.Dual ℂ Y.obj.V →ₗ[ℂ] ℂ := (pivotalCap (p) Y).val.hom.hom
  change TensorProduct.rid ℂ X.obj.V
    (cap.lTensor X.obj.V (TensorProduct.assoc ℂ X.obj.V Y.obj.V (Module.Dual ℂ Y.obj.V)
      (f.val.hom.hom.rTensor (Module.Dual ℂ Y.obj.V)
        ((TensorProduct.assoc ℂ X.obj.V Y.obj.V (Module.Dual ℂ Y.obj.V)).symm
          (x ⊗ₜ[ℂ] coevaluation ℂ Y.obj.V 1))))) = _
  rw [Y.p.coevaluation_eq, TensorProduct.tmul_sum, map_sum, map_sum, map_sum, map_sum, map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [TensorProduct.assoc_symm_tmul, LinearMap.rTensor_tmul]
  rfl

end DynkinType
end CatLib.WZW
