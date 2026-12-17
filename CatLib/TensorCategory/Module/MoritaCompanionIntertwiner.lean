/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-11 22:13:00 +08:00
-/
module

public import CatLib.TensorCategory.Module.MoritaCompanionAction
public import CatLib.TensorCategory.Module.MoritaIntertwiner
public import CatLib.TensorCategory.Module.PrecompositionFaithful

/-! # Intertwining both actions on the Morita companion (EGNO 7.12.16)

The component at `H : M ⥤ C` and `x : M` is the lineator of the acting
endofunctor at `H(x)`. Its associativity with the original action is the
lineator pentagon. Compatibility with composition is the formula for
the lineator of a composite module functor.
-/

@[expose] public section
noncomputable section
namespace CatLib.DualModuleCategory

open CategoryTheory MonoidalCategory MonoidalOpposite MonoidalLeftAction Limits
open RightExactModuleFunctor Functor.LaxLeftLinear Functor.OplaxMonoidal
open scoped MonoidalLeftAction
set_option backward.isDefEq.respectTransparency false
attribute [local instance] regularLinearModuleCategory RightExactModuleFunctor.abelian

universe u v w
variable (k : Type*) [Field k] {C : Type u} [Category.{v} C] [FiniteMultitensorCategory k C]
    {M : Type w} [Category.{v} M] [Abelian M] [Linear k M] [MonoidalLeftAction C M]
    [LinearModuleCategory C M k] [FiniteAbelianCategory k M] (exactM : IsExactModuleAction C M)

local notation "D" => (DualModuleCategory C M k)ᴹᵒᵖ
local notation "Q" => RightExactModuleFunctor C M C k
local notation "W" => RightExactModuleFunctor D Q D k
local notation "A" => moritaSecondDual k C M
local notation "K" => moritaSecondDual k D Q
local notation "J" => moritaCompanionModule k exactM

set_option maxHeartbeats 1400000 in
/-- The comparison for a fixed acting endofunctor is a module isomorphism. -/
def moritaCompanionIso (a : D) :
    letI := reverseFiniteMultitensorOfExact k exactM
    letI : RigidCategory D := (reverseFiniteMultitensorOfExact k exactM).rigid
    letI := (regularMoritaImage k exactM).1
    letI := (regularMoritaImage k exactM).2.1
    letI := regularLinearModuleCategory (C := D) k
    letI := RestrictAction.action (A) W
    a.unmop.unmop.obj.comp J ≅ (J).comp (RestrictAction.restrict (A) ((K).obj a).unmop.unmop.obj) := by
  let := reverseFiniteMultitensorOfExact k exactM
  let : RigidCategory D := (reverseFiniteMultitensorOfExact k exactM).rigid
  let := (regularMoritaImage k exactM).1
  let := (regularMoritaImage k exactM).2.1
  let := regularLinearModuleCategory (C := D) k
  letI := RestrictAction.action (A) W
  let F := a.unmop.unmop.obj.comp J
  let G := (J).comp (RestrictAction.restrict (A) ((K).obj a).unmop.unmop.obj)
  let i : F.toFunctor ≅ G.toFunctor := NatIso.ofComponents (moritaCompanionApp k exactM a) (by
    intro m n f
    apply ObjectProperty.hom_ext
    apply ModuleFunctor.Hom.ext
    apply NatTrans.ext
    funext H
    apply Quiver.Hom.unmop_inj
    apply Quiver.Hom.unmop_inj
    apply ObjectProperty.hom_ext
    apply ModuleFunctor.Hom.ext
    ext x
    exact μₗ_naturality_right a.unmop.unmop.obj.toFunctor (H.obj.toFunctor.obj x) f)
  have h : IsModuleNatTrans C i.hom := by
    intro X m
    apply ObjectProperty.hom_ext
    apply ModuleFunctor.Hom.ext
    apply NatTrans.ext
    funext H
    apply Quiver.Hom.unmop_inj
    apply Quiver.Hom.unmop_inj
    apply ObjectProperty.hom_ext
    apply ModuleFunctor.Hom.ext
    ext x
    let V := H.obj.toFunctor.obj x
    let T := a.unmop.unmop.obj.toFunctor
    change ((𝟙 _ ≫ 𝟙 _ ≫ (αₗ V X (T.obj m)).hom) ≫ V ⊴ₗ μₗ T X m) ≫ μₗ T V (X ⊙ₗ m) =
      μₗ T (V ⊗ X) m ≫ 𝟙 _ ≫ T.map (𝟙 _ ≫ 𝟙 _ ≫ (αₗ V X m).hom)
    simp only [Category.id_comp, Category.assoc, μₗ_associativity]
  exact ModuleFunctor.isoMk i h (h.inv i)

set_option maxHeartbeats 1800000 in
/-- The companion intertwines the action of the reverse dual with the
action transported along its own second-dual tensor comparison. -/
def moritaCompanionIntertwiner :
    letI := reverseFiniteMultitensorOfExact k exactM
    letI : RigidCategory D := (reverseFiniteMultitensorOfExact k exactM).rigid
    letI := (regularMoritaImage k exactM).1
    letI := (regularMoritaImage k exactM).2.1
    letI := regularLinearModuleCategory (C := D) k
    MoritaIntertwiner (k := k) (A) (K) (J) := by
  let := reverseFiniteMultitensorOfExact k exactM
  let : RigidCategory D := (reverseFiniteMultitensorOfExact k exactM).rigid
  let := (regularMoritaImage k exactM).1
  let := (regularMoritaImage k exactM).2.1
  let := regularLinearModuleCategory (C := D) k
  refine { iso := moritaCompanionIso k exactM, natural := ?_, assoc := ?_, unit := ?_ }
  · intro a b f m
    apply ObjectProperty.hom_ext
    apply ModuleFunctor.Hom.ext
    apply NatTrans.ext
    funext H
    apply Quiver.Hom.unmop_inj
    apply Quiver.Hom.unmop_inj
    apply ObjectProperty.hom_ext
    apply ModuleFunctor.Hom.ext
    ext x
    exact f.unmop.unmop.hom.comm (H.obj.toFunctor.obj x) m |>.symm
  · intro a b m
    apply ObjectProperty.hom_ext
    apply ModuleFunctor.Hom.ext
    apply NatTrans.ext
    funext H
    apply Quiver.Hom.unmop_inj
    apply Quiver.Hom.unmop_inj
    apply ObjectProperty.hom_ext
    apply ModuleFunctor.Hom.ext
    ext x
    let V := H.obj.toFunctor.obj x
    let S := a.unmop.unmop.obj.toFunctor
    let T := b.unmop.unmop.obj.toFunctor
    change (μₗ T V (S.obj m) ≫ T.map (μₗ S V m)) ≫ (𝟙 _ ≫ 𝟙 _ ≫ 𝟙 _) =
      μₗ T V (S.obj m) ≫ T.map (μₗ S V m)
    simp
  · intro m
    apply ObjectProperty.hom_ext
    apply ModuleFunctor.Hom.ext
    apply NatTrans.ext
    funext H
    apply Quiver.Hom.unmop_inj
    apply Quiver.Hom.unmop_inj
    apply ObjectProperty.hom_ext
    apply ModuleFunctor.Hom.ext
    ext x
    change 𝟙 _ ≫ (𝟙 _ ≫ 𝟙 _ ≫ 𝟙 _) = 𝟙 _
    simp

end CatLib.DualModuleCategory
