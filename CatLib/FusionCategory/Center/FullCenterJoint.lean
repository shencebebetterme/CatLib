/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-18 04:42:21 +08:00
-/
module

public import CatLib.FusionCategory.Center.FullCenterEvaluation

/-! # Joint faithfulness of full-center evaluations -/

@[expose] public section
noncomputable section
namespace CatLib.FullCenter
open CategoryTheory Limits MonoidalCategory MonoidalLeftAction ModuleInternalHom FusionCenter
open scoped MonoidalLeftAction MonObj Classical
attribute [local instance] Abelian.hasFiniteBiproducts
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1200000
variable {C : Type*} [Category* C] [FusionCategory ℂ C] {A : C} [MonObj A] (P : FullCenter A)
local notation "M" => RightModules A
local notation "Z" => Sigma.fst P.obj

variable [Fintype (SimpleClass (RightModules A))]
  {H : SimpleClass (RightModules A) → C}
  (r : ∀ i : SimpleClass (RightModules A), ModuleInternalHom C i.rep i.rep (H i))
local instance (m : M) : (actionRight C m).Additive :=
  Functor.additive_of_preserves_binary_products _

def joint : P.obj.1 ⟶ ⨁ H := biproduct.lift (fun i => P.component (r i))

@[reassoc] theorem joint_π (i : SimpleClass (RightModules A)) :
    P.joint r ≫ biproduct.π H i = P.component (r i) := biproduct.lift_π _ _

theorem zero_action {V : C} (v : V ⟶ P.obj.1) (h : v ≫ P.joint r = 0)
    (ss : ∀ m : RightModules A, IsFiniteSemisimple m) (m : RightModules A) :
    v ⊵ₗ m ≫ operationHom P.map P.central m = 0 := by
  have zero (i : SimpleClass (M)) : v ⊵ₗ i.rep ≫ operationHom P.map P.central i.rep = 0 := by
    rw [← P.component_eval (r i),← Category.assoc,← comp_actionHomLeft,← P.joint_π r,
      ← Category.assoc,h,zero_comp,show (0 : V ⟶ H i) ⊵ₗ i.rep = 0 from
        (actionRight C i.rep).map_zero _ _,zero_comp]
  obtain ⟨n,f,⟨e⟩⟩ := (ss m).exists_rep_decomposition
  apply (cancel_mono e.hom).mp
  apply biproduct.hom_ext
  intro j
  let g := e.hom ≫ biproduct.π _ j
  have t : operationHom P.map P.central m ≫ g =
      (Z) ⊴ₗ g ≫ operationHom P.map P.central (f j).rep :=
    ((toFamily P.map P.central).transformation.naturality g).symm
  simp only [Category.assoc,zero_comp]
  rw [t,← action_exchange_assoc,zero,comp_zero]

theorem stable_component {V : C} (v : V ⟶ P.obj.1) (h : v ≫ P.joint r = 0)
    (ss : ∀ m : RightModules A, IsFiniteSemisimple m) (X : C) (i : SimpleClass (RightModules A)) :
    v ▷ X ≫ (P.obj.2.β X).hom ≫ X ◁ P.component (r i) = 0 := by
  let w := (r i).actTarget X (Xᘁ)
  apply w.homEquiv.injective
  have eval {U : C} (g : U ⟶ X ⊗ H i) : w.homEquiv g = g ⊵ₗ i.rep ≫ w.eval := w.homEquiv_eq g
  have q : w.eval = (αₗ X (H i) i.rep).hom ≫ X ⊴ₗ (r i).eval := (r i).actTarget_eval X (Xᘁ)
  rw [eval,eval,q,show (0 : V ⊗ X ⟶ X ⊗ H i) ⊵ₗ i.rep = 0 from
    (actionRight C i.rep).map_zero _ _,zero_comp]
  have t : operationHom P.map P.central (X ⊙ₗ i.rep) =
      (αₗ (Z) X i.rep).inv ≫ (P.obj.2.β X).hom ⊵ₗ i.rep ≫ (αₗ X (Z) i.rep).hom ≫
        X ⊴ₗ operationHom P.map P.central i.rep :=
    by
      simpa only [centralActionIso,Iso.trans_hom,Iso.symm_hom,Functor.mapIso_hom,Category.assoc]
        using! (toFamily P.map P.central).compatible X i.rep
  simp only [comp_actionHomLeft,whiskerRight_actionHomLeft,whiskerLeft_actionHomLeft,Category.assoc,
    Iso.inv_hom_id_assoc]
  rw [← actionHomRight_comp,component_eval,← t,P.zero_action r v h ss,comp_zero]

theorem joint_mono (ss : ∀ m : RightModules A, IsFiniteSemisimple m) :
    Mono (P.joint r) := by
  have st (X : C) : kernel.ι (P.joint r) ▷ X ≫ (P.obj.2.β X).hom ≫ X ◁ P.joint r = 0 := by
    let F := tensorLeft X
    erw [← Category.comp_id (kernel.ι _ ▷ X ≫ _ ≫ _),← F.map_id (⨁ H),← biproduct.total,
      F.map_sum, Preadditive.comp_sum]
    apply Finset.sum_eq_zero
    intro i _
    rw [F.map_comp, ← Category.assoc]
    change (_ ≫ X ◁ biproduct.π H i) ≫ _ = _
    suffices kernel.ι (P.joint r) ▷ X ≫ (P.obj.2.β X).hom ≫
        X ◁ P.joint r ≫ X ◁ biproduct.π H i = 0 by
      simpa only [Category.assoc,zero_comp] using
        congrArg (fun a => a ≫ F.map (biproduct.ι H i)) this
    rw [← whiskerLeft_comp,joint_π]
    exact P.stable_component r _ (kernel.condition _) ss X i
  let (X : C) : PreservesFiniteLimits (tensorLeft X) := by
    let := (tensorLeftAdjunction X Xᘁ).isRightAdjoint
    infer_instance
  obtain ⟨W,f,z,t⟩ := central_kernel («Z» := P.obj) (P.joint r) st
  apply t
  have q : operationHom (f.f ≫ P.map) (precomp f P.central) (regular A) = 0 := by
    rw [operationHom_precomp]
    exact P.zero_action r _ z ss _
  have w : f.f ≫ P.map = 0 := by
    refine (atAlgebraUnit_toFamily _ (precomp f P.central)).symm.trans ?_
    change (ρ_ W.1).inv ≫ W.1 ◁ η[A] ≫
      (operationHom (f.f ≫ P.map) (precomp f P.central) (regular A)).f = 0
    rw [q]
    change _ ≫ _ ≫ (0 : W.1 ⊗ A ⟶ A) = 0
    rw [comp_zero,comp_zero]
  have g : f = 0 := P.hom_ext f 0 (by change _ = 0 ≫ P.map; rw [w,zero_comp])
  exact congrArg Center.Hom.f g

end CatLib.FullCenter
