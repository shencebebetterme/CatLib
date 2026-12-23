/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-23 09:28:46 +08:00
-/
module

public import CatLib.TensorCategory.Module.FiberDual.Tensorator
public import CatLib.Models.FiniteVectorSpaces.LinearEquivalence

/-! # Recovering the action of every matrix coefficient from the module constraint -/

@[expose] public section
noncomputable section
namespace CatLib.FiniteFiberFunctor
open CategoryTheory Limits MonoidalCategory MonoidalLeftAction MonoidalOpposite
open MatrixCoefficient Functor.LaxMonoidal Functor.OplaxLeftLinear
open scoped TensorProduct MonoidalLeftAction CatLib.FiniteVectorSpaces
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 850000
set_option maxRecDepth 3200
universe u
variable {k : Type u} [Field k] {C : Type*} [Category* C] [FiniteTensorCategory k C]
    (P : FiniteFiberFunctor k C)

namespace Dual
set_option quotPrecheck false
local notation "U" => P.F ⋙ (ModuleCat.isFG k).ι
variable [HasCoend (bifunctor (P.F ⋙ (ModuleCat.isFG k).ι))]
attribute [local instance] finite
local notation "H" => (Coend (U))ᵐᵒᵖ
variable (V : FiniteModuleRep k (Coend (P.F ⋙ (ModuleCat.isFG k).ι))ᵐᵒᵖ)
local notation "D" => DualModuleCategory C P.Vec k
open Functor.LaxLeftLinear Functor.LeftLinear
attribute [local instance] linear
attribute [local instance] endofunctorMonoidalCategory

theorem recover (X : C) (φ : Module.Dual k ((U).obj X)) (x : (U).obj X) (v : V.V) :
    ∑ i, φ (Module.finBasis k ((U).obj X) i) •
      V.ρ (MulOpposite.op (coeff (U) X ((Module.finBasis k ((U).obj X)).coord i) x)) v =
        V.ρ (MulOpposite.op (coeff (U) X φ x)) v := by
  have e := congrArg (((V.eval v).comp (MulOpposite.opLinearEquiv k).toLinearMap).comp ((bilinear (U) X).flip x))
    ((Module.finBasis k ((U).obj X)).sum_dual_apply_smul_coord φ)
  rw [map_sum] at e
  simp only [map_smul] at e
  exact e

variable {V} {W : FiniteModuleRep k (Coend (P.F ⋙ (ModuleCat.isFG k).ι))ᵐᵒᵖ}

/-- A linear map which commutes with the lineators intertwines every coefficient. -/
theorem intertwines (f : V.V ⟶ W.V)
    (h : IsModuleNatTrans C (tensorMap P (V := V) (W := W) f)) (a : (Coend (U))ᵐᵒᵖ) (v : V.V) :
    f.hom (V.ρ a v) = W.ρ a (f.hom v) := by
  obtain ⟨a,rfl⟩ := MulOpposite.op_surjective a
  induction a using coeff_induction (U) with
  | zero => simp
  | add _ _ e d => simp only [MulOpposite.op_add,map_add,LinearMap.add_apply,e,d]
  | pure X φ x =>
    let l := Vec.line P
    let t := (module_iff P _).mp h X l
    let r : (U).obj X ⊗[k] (W.V ⊗[k] k) →ₗ[k] W.V :=
      (TensorProduct.lid k W.V).toLinearMap ∘ₗ
        TensorProduct.map φ (TensorProduct.rid k W.V).toLinearMap
    have e : move (U) W X k (f.hom v ⊗ₜ[k] (x ⊗ₜ[k] (1 : k))) =
        (f.hom.rTensor k).lTensor ((U).obj X)
          (move (U) V X k (v ⊗ₜ[k] (x ⊗ₜ[k] (1 : k)))) :=
      congrArg (fun g : raw P ((act P V).obj (X ⊙ₗ l)) ⟶ raw P (X ⊙ₗ (act P W).obj l) =>
        g.hom.hom (v ⊗ₜ[k] (x ⊗ₜ[k] (1 : k)))) t
    have eq := congrArg r e.symm
    rw [← recover P V X φ x v,← recover P W X φ x (f.hom v),map_sum]
    simpa only [r,move_basis (U) _ X k (Module.finBasis k ((U).obj X)),map_sum,
      LinearMap.lTensor_tmul,LinearMap.rTensor_tmul,LinearMap.comp_apply,TensorProduct.map_tmul,
      LinearEquiv.coe_coe,TensorProduct.lid_tmul,TensorProduct.rid_tmul,one_smul,map_smul] using eq

local notation "L" => curriedActionMop (FGModuleCat k) (FGModuleCat k)

instance faithful : (functor P).Faithful where
  map_injective {V W} f g e := by
    let := FiniteVectorSpaces.curriedAction_faithful k
    have t : (FGModuleCat.ofHom f.hom.hom : space P V ⟶ space P W) =
        FGModuleCat.ofHom g.hom.hom := (L).map_injective
          (congrArg (fun a => a.unmop.hom.hom.mop) e)
    exact FiniteModuleRep.hom_ext (congrArg (fun a => a.hom) t)

instance full : (functor P).Full where
  map_surjective {V W} f := by
    let := FiniteVectorSpaces.curriedAction_full k
    obtain ⟨g,h⟩ := (L).map_surjective (X := space P V) (Y := space P W) f.unmop.hom.hom.mop
    have e : tensorMap P (V := V) (W := W) g.hom = f.unmop.hom.hom := congrArg Quiver.Hom.unmop h
    have t : IsModuleNatTrans C (tensorMap P (V := V) (W := W) g.hom) := by
      rw [e]
      exact f.unmop.hom.comm
    refine ⟨⟨g.hom,intertwines P g.hom t⟩,?_⟩
    apply Quiver.Hom.unmop_inj
    apply ObjectProperty.hom_ext
    apply ModuleFunctor.Hom.ext
    exact e

end Dual
end CatLib.FiniteFiberFunctor
