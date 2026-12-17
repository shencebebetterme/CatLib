/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-11 20:36:56 +08:00
-/
module

public import CatLib.HopfAlgebra.QuasiRep.Associator

/-! # The pentagon on quasi-bialgebra modules

Use the ordinary vector space identifications to put all five vertices in
right-associated order. Each edge then acts by one factor of EGNO (5.22).
The two composites agree because this action is an algebra homomorphism.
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

local notation "T₄" => H ⊗[k] (H ⊗[k] (H ⊗[k] H))
variable (W X Y Z : FiniteModuleRep k H)

/-- The four independent actions, on a right-associated tensor product. -/
def fourAction : T₄ →ₐ[k] Module.End k (W.V ⊗[k] (X.V ⊗[k] (Y.V ⊗[k] Z.V))) :=
  Module.endTensorEndAlgHom.comp (Algebra.TensorProduct.map W.ρ (tripleAction X Y Z))

theorem fourAction_apply (p : T₄) (w : W.V) (x : X.V) (y : Y.V) (z : Z.V) :
    fourAction W X Y Z p (w ⊗ₜ[k] (x ⊗ₜ[k] (y ⊗ₜ[k] z))) =
      TensorProduct.map (W.eval w)
        (TensorProduct.map (X.eval x) (TensorProduct.map (Y.eval y) (Z.eval z))) p := by
  induction p using TensorProduct.inductionOn with
  | tmul a b =>
    change W.ρ a w ⊗ₜ[k] (tripleAction X Y Z b (x ⊗ₜ[k] (y ⊗ₜ[k] z))) = _
    rw [tripleAction_apply, TensorProduct.map_tmul]
    rfl
  | add a b ha hb => rw [map_add, LinearMap.add_apply, ha, hb, map_add]

local notation "act" => fourAction W X Y Z
local notation "φ" => Q.associator.val
local notation "δ" => Q.delta.toLinearMap

/-- The first step on the two-edge path applies Δ in the first slot of Φ. -/
private theorem first (w : W.V) (x : X.V) (y : Y.V) (z : Z.V) :
    TensorProduct.assoc k W.V X.V (Y.V ⊗[k] Z.V)
      (Q.associatorEquiv (Q.tensor W X) Y Z (w ⊗ₜ[k] x ⊗ₜ[k] y ⊗ₜ[k] z)) =
      act (deltaFirst δ φ) (w ⊗ₜ[k] (x ⊗ₜ[k] (y ⊗ₜ[k] z))) := by
  rw [associatorEquiv_apply, eval_tensor, ← LinearMap.map_rTensor, fourAction_apply]
  exact (TensorProduct.map_map_assoc _ _ _ _).symm

/-- The second step applies Δ in the last slot. -/
private theorem last (t : (W.V ⊗[k] X.V) ⊗[k] (Y.V ⊗[k] Z.V)) :
    Q.associatorEquiv W X (Q.tensor Y Z) t =
      act (((δ).lTensor H |>.lTensor H) φ) (TensorProduct.assoc k W.V X.V (Y.V ⊗[k] Z.V) t) := by
  suffices h : (Q.associatorEquiv W X (Q.tensor Y Z)).toLinearMap =
      act (((δ).lTensor H |>.lTensor H) φ) ∘ₗ
        (TensorProduct.assoc k W.V X.V (Y.V ⊗[k] Z.V)).toLinearMap from LinearMap.congr_fun h t
  refine TensorProduct.ext_fourfold' fun w x y z => ?_
  change Q.associatorEquiv W X (Q.tensor Y Z) ((w ⊗ₜ[k] x) ⊗ₜ[k] (y ⊗ₜ[k] z)) =
    act _ (w ⊗ₜ[k] (x ⊗ₜ[k] (y ⊗ₜ[k] z)))
  rw [associatorEquiv_apply, eval_tensor, fourAction_apply, LinearMap.map_lTensor,
    LinearMap.map_comp_lTensor]
  rfl

/-- Vector-space identification at the vertex reached by acting on the first three slots. -/
private def middleSource :
    W.V ⊗[k] (X.V ⊗[k] Y.V) ⊗[k] Z.V →ₗ[k] W.V ⊗[k] (X.V ⊗[k] (Y.V ⊗[k] Z.V)) :=
  ((TensorProduct.assoc k X.V Y.V Z.V).toLinearMap.lTensor W.V) ∘ₗ
    (TensorProduct.assoc k W.V (X.V ⊗[k] Y.V) Z.V).toLinearMap

/-- The first edge on the three-edge path acts by Φ on the first three slots. -/
private theorem append (w : W.V) (x : X.V) (y : Y.V) (z : Z.V) :
    middleSource W X Y Z (Q.associatorEquiv W X Y (w ⊗ₜ[k] x ⊗ₜ[k] y) ⊗ₜ[k] z) =
      act (appendOne φ) (w ⊗ₜ[k] (x ⊗ₜ[k] (y ⊗ₜ[k] z))) := by
  rw [associatorEquiv_apply, fourAction_apply]
  generalize φ = p
  induction p using TensorProduct.inductionOn with
  | tmul a b =>
    induction b using TensorProduct.inductionOn with
    | tmul b c => simp [appendOne, middleSource]
    | add b c hb hc =>
      simp only [appendOne, TensorProduct.tmul_add, TensorProduct.add_tmul, map_add] at hb hc ⊢
      rw [hb, hc]
  | add a b ha hb =>
    simp only [appendOne, TensorProduct.add_tmul, map_add] at ha hb ⊢
    rw [ha, hb]

/-- The second edge uses the tensor action on the middle pair. -/
private theorem middle (t : W.V ⊗[k] (X.V ⊗[k] Y.V) ⊗[k] Z.V) :
    ((TensorProduct.assoc k X.V Y.V Z.V).toLinearMap.lTensor W.V)
      (Q.associatorEquiv W (Q.tensor X Y) Z t) =
      act (deltaMiddle δ φ) (middleSource W X Y Z t) := by
  suffices h : ((TensorProduct.assoc k X.V Y.V Z.V).toLinearMap.lTensor W.V) ∘ₗ
      (Q.associatorEquiv W (Q.tensor X Y) Z).toLinearMap =
      act (deltaMiddle δ φ) ∘ₗ middleSource W X Y Z from LinearMap.congr_fun h t
  refine TensorProduct.ext_fourfold'' fun w x y z => ?_
  change ((TensorProduct.assoc k X.V Y.V Z.V).toLinearMap.lTensor W.V)
      (Q.associatorEquiv W (Q.tensor X Y) Z (w ⊗ₜ[k] (x ⊗ₜ[k] y) ⊗ₜ[k] z)) =
    act _ (w ⊗ₜ[k] (x ⊗ₜ[k] (y ⊗ₜ[k] z)))
  rw [associatorEquiv_apply, eval_tensor, fourAction_apply]
  generalize φ = p
  induction p using TensorProduct.inductionOn with
  | tmul a b =>
    simp only [deltaMiddle, TensorProduct.map_tmul, LinearMap.lTensor_tmul, LinearMap.comp_apply,
      LinearEquiv.coe_coe, ← LinearMap.map_rTensor, TensorProduct.map_map_assoc]
    rfl
  | add a b ha hb => simp only [deltaMiddle, map_add] at ha hb ⊢; rw [ha, hb]

/-- The last edge acts by Φ on the final three slots. -/
private theorem prepend (t : W.V ⊗[k] (X.V ⊗[k] Y.V ⊗[k] Z.V)) :
    ((Q.associatorEquiv X Y Z).toLinearMap.lTensor W.V) t =
      act ((1 : H) ⊗ₜ[k] φ) (((TensorProduct.assoc k X.V Y.V Z.V).toLinearMap.lTensor W.V) t) := by
  induction t using TensorProduct.inductionOn with
  | tmul w b =>
    change w ⊗ₜ[k] Q.associatorEquiv X Y Z b =
      W.ρ 1 w ⊗ₜ[k] tripleAction X Y Z φ (TensorProduct.assoc k X.V Y.V Z.V b)
    rw [map_one]
    rfl
  | add a b ha hb => simp only [map_add, ha, hb]

/-- Equation (5.22) is the pentagon for the isomorphisms (5.25). -/
theorem associatorIso_pentagon :
    Q.tensorMap (Q.associatorIso W X Y).hom (𝟙 Z) ≫
      (Q.associatorIso W (Q.tensor X Y) Z).hom ≫ Q.tensorMap (𝟙 W) (Q.associatorIso X Y Z).hom =
    (Q.associatorIso (Q.tensor W X) Y Z).hom ≫ (Q.associatorIso W X (Q.tensor Y Z)).hom := by
  refine FiniteModuleRep.hom_ext (ModuleCat.hom_ext ?_)
  refine TensorProduct.ext_fourfold fun (w : W.V) (x : X.V) (y : Y.V) (z : Z.V) => ?_
  change ((Q.associatorEquiv X Y Z).toLinearMap.lTensor W.V)
    (Q.associatorEquiv W (Q.tensor X Y) Z
      (Q.associatorEquiv W X Y (w ⊗ₜ[k] x ⊗ₜ[k] y) ⊗ₜ[k] z)) =
    Q.associatorEquiv W X (Q.tensor Y Z)
      (Q.associatorEquiv (Q.tensor W X) Y Z (w ⊗ₜ[k] x ⊗ₜ[k] y ⊗ₜ[k] z))
  rw [prepend, middle, append, last, first]
  have h := congrArg (fun p => act p (w ⊗ₜ[k] (x ⊗ₜ[k] (y ⊗ₜ[k] z)))) Q.pentagon
  simp only [map_mul, Module.End.mul_apply] at h
  exact h.symm

end CatLib.QuasiBialgebra
