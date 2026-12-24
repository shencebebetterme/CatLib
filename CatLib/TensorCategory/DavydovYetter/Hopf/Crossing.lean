/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-25 04:30:39 +08:00
-/
module

public import CatLib.TensorCategory.DavydovYetter.Hopf.Reconstruct
public import CatLib.HopfAlgebra.FiniteAntipode
public import CatLib.HopfAlgebra.YetterDrinfeld.Crossing

/-! # The relative crossing determined by a left comodule
-/

@[expose] public section
noncomputable section
namespace CatLib.DavydovYetter.Hopf
open CategoryTheory Category Limits MonoidalCategory
open scoped TensorProduct ModuleCat
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000

universe u
variable (k H : Type u) [Field k] [Ring H] [HopfAlgebra k H] [FiniteDimensional k H]

open FiniteModuleRep Coalgebra
local notation "U" => forgetFinite k H
local notation "L" => regular k H
open FiniteRightComodule
local notation "M" => FiniteRightComodule k (Coopposite H)
local notation "Z" => RelativeCenter (forgetFinite k H)
variable (V : FiniteRightComodule k (Coopposite H)) (X Y : FiniteModuleRep k H)

/-- The space of a left comodule, as a finite-dimensional vector space. -/
abbrev space : FGModuleCat.{u} k := FGModuleCat.of k V.obj

/-- Apply the coaction coefficient to a vector of the representation.
The inverse crossing uses the antipode of the coopposite. -/
def cross : V.obj ⊗[k] X.V ≃ₗ[k] X.V ⊗[k] V.obj :=
  letI := Coopposite.hopfAlgebra (finite_antipode_bijective k H)
  YetterDrinfeld.crossingEquiv k (Coopposite H) X.ρ V

theorem cross_tmul (v : V.obj) (x : X.V) :
    cross k H V X (v ⊗ₜ[k] x) = (X.eval x).rTensor V.obj (V.leftCoaction.coact v) := by
  change YetterDrinfeld.crossing k (Coopposite H) X.ρ V (v ⊗ₜ[k] x) = _
  rw [YetterDrinfeld.crossing_tmul, leftCoaction_apply]
  generalize V.coaction.coact v = t
  induction t with
  | tmul w a => rfl
  | add s t hs ht => simp only [map_add, hs, ht]

theorem cross_natural (f : X ⟶ Y) (v : V.obj) (x : X.V) :
    cross k H V Y (v ⊗ₜ[k] f.hom.hom x) = f.hom.hom.rTensor V.obj (cross k H V X (v ⊗ₜ[k] x)) := by
  rw [cross_tmul, cross_tmul, ← eval_map, LinearMap.rTensor_comp_apply]

omit [FiniteDimensional k H] in
/-- Whiskering a crossing after a coaction, evaluated on an arbitrary tensor. -/
theorem cross_after (t : H ⊗[k] V.obj) (x : X.V) (y : Y.V) :
    (TensorProduct.assoc k X.V Y.V V.obj)
      ((TensorProduct.map (X.eval x) (Y.eval y)).rTensor V.obj
        ((comul (R := k)).rTensor V.obj t)) =
      TensorProduct.map (X.eval x) ((Y.eval y).rTensor V.obj)
        (TensorProduct.assoc k H H V.obj ((comul (R := k)).rTensor V.obj t)) := by
  induction t with
  | tmul a v =>
    rw [LinearMap.rTensor_tmul]
    generalize comul (R := k) a = s
    induction s with
    | tmul b c => rfl
    | add s t hs ht => simp only [TensorProduct.add_tmul, map_add, hs, ht]
  | add s t hs ht => simp only [map_add, hs, ht]

theorem cross_tensor (v : V.obj) (x : X.V) (y : Y.V) :
    cross k H V (FiniteModuleRep.tensor X Y) (v ⊗ₜ[k] (x ⊗ₜ[k] y)) =
      (TensorProduct.assoc k X.V Y.V V.obj).symm
        ((cross k H V Y).toLinearMap.lTensor X.V
          (TensorProduct.assoc k X.V V.obj Y.V (cross k H V X (v ⊗ₜ[k] x) ⊗ₜ[k] y))) := by
  apply (TensorProduct.assoc k X.V Y.V V.obj).injective
  rw [LinearEquiv.apply_symm_apply, cross_tmul, cross_tmul, eval_tensor,
    LinearMap.rTensor_comp_apply]
  refine (cross_after k H V X Y _ x y).trans ?_
  have h := DFunLike.congr_fun V.leftCoaction.coassoc v
  change V.leftCoaction.coact.lTensor H (V.leftCoaction.coact v) =
    TensorProduct.assoc k H H V.obj ((comul (R := k)).rTensor V.obj
      (V.leftCoaction.coact v)) at h
  rw [← h]
  generalize V.leftCoaction.coact v = t
  induction t with
  | tmul a w =>
    rw [LinearMap.lTensor_tmul, TensorProduct.map_tmul, LinearMap.rTensor_tmul,
      TensorProduct.assoc_tmul, LinearMap.lTensor_tmul]
    exact congrArg (fun z => X.eval x a ⊗ₜ[k] z) (cross_tmul k H V Y w y).symm
  | add s t hs ht => simp only [map_add, TensorProduct.add_tmul, hs, ht]

end CatLib.DavydovYetter.Hopf
