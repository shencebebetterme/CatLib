/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-11 22:11:31 +08:00
-/
module

public import CatLib.TensorCategory.Module.MoritaCompanion
public import CatLib.TensorCategory.Module.DoubleDualDensity

/-! # The companion and the action of the reverse dual (EGNO 7.12.16)

An endofunctor `a` of the base module category sends the value
`H(x) ⊙ m` to `a(H(x) ⊙ m)`. Its strong lineator identifies this
with `H(x) ⊙ a(m)`. The identification is equivariant and natural in `H`.
-/

@[expose] public section
noncomputable section
namespace CatLib.DualModuleCategory

open CategoryTheory MonoidalCategory MonoidalOpposite MonoidalLeftAction Limits
open RightExactModuleFunctor Functor.LaxLeftLinear Functor.LeftLinear
open scoped MonoidalLeftAction
set_option backward.isDefEq.respectTransparency false
attribute [local instance] regularLinearModuleCategory RightExactModuleFunctor.abelian

section
variable {k : Type*} [Field k] {C M : Type*} [Category* C] [MonoidalCategory C]
  [Abelian C] [Linear k C] [Category* M] [Abelian M] [Linear k M] [MonoidalLeftAction C M]
  [∀ t : M, PreservesFiniteColimits (actionRight C t)] [∀ t : M, (actionRight C t).Linear k]

/-- The transformation of rank-one functors used for double duality is invertible. -/
def rankOneLineatorIso (H : RightExactModuleFunctor C M C k) (P : DualModuleCategory C M k)
    (m : M) : rankOne H (P.unmop.obj.toFunctor.obj m) ≅ P ⊗ rankOne H m := by
  let F := (rankOne H (P.unmop.obj.toFunctor.obj m)).unmop
  let G := (P ⊗ rankOne H m).unmop
  let i : F.obj.toFunctor ≅ G.obj.toFunctor :=
    NatIso.ofComponents (fun x => μₗIso P.unmop.obj.toFunctor (H.obj.toFunctor.obj x) m)
      (fun f => μₗ_naturality_left _ (H.obj.toFunctor.map f) m)
  have h : IsModuleNatTrans C i.hom := (rankOneLineator H P m).unmop.hom.comm
  exact (ObjectProperty.isoMk _ (ModuleFunctor.isoMk (F := F.obj) (G := G.obj)
    i h (h.inv i))).mop

end

universe u v w
variable (k : Type*) [Field k] {C : Type u} [Category.{v} C] [FiniteMultitensorCategory k C]
    {M : Type w} [Category.{v} M] [Abelian M] [Linear k M] [MonoidalLeftAction C M]
    [LinearModuleCategory C M k] [FiniteAbelianCategory k M] (exactM : IsExactModuleAction C M)

local notation "D" => (DualModuleCategory C M k)ᴹᵒᵖ
local notation "Q" => RightExactModuleFunctor C M C k
local notation "B" => RightExactModuleFunctor C M M k
local notation "U" => RightExactModuleFunctor D Q B k
local notation "W" => RightExactModuleFunctor D Q D k
local notation "A" => moritaSecondDual k C M

local notation "J" => moritaCompanion k exactM

/-- The companion with its module structure, independent of faithfulness. -/
def moritaCompanionModule :
    letI := reverseFiniteMultitensorOfExact k exactM
    letI := RestrictAction.action (A) W
    ModuleFunctor C M W := by
  let := reverseFiniteMultitensorOfExact k exactM
  letI := RestrictAction.action (A) W
  exact { toFunctor := J, linear := moritaCompanion_linear k exactM }

set_option maxHeartbeats 1200000 in
/-- The companion intertwines `a` with right translation by `a`. -/
def moritaCompanionApp (a : D) (m : M) :
    letI := reverseFiniteMultitensorOfExact k exactM
    letI : RigidCategory D := (reverseFiniteMultitensorOfExact k exactM).rigid
    (J).obj (a.unmop.unmop.obj.toFunctor.obj m) ≅
      (postcompose Q ((ModuleFunctor.regularExactAction k D).obj a)).obj ((J).obj m) := by
  let := reverseFiniteMultitensorOfExact k exactM
  let : RigidCategory D := (reverseFiniteMultitensorOfExact k exactM).rigid
  let F := (J).obj (a.unmop.unmop.obj.toFunctor.obj m)
  let G := (postcompose Q ((ModuleFunctor.regularExactAction k D).obj a)).obj ((J).obj m)
  let i : F.obj.toFunctor ≅ G.obj.toFunctor :=
    NatIso.ofComponents (fun H => (rankOneLineatorIso H a.unmop m).mop) (by
      intro H I f
      apply Quiver.Hom.unmop_inj
      apply Quiver.Hom.unmop_inj
      apply ObjectProperty.hom_ext
      apply ModuleFunctor.Hom.ext
      ext x
      exact μₗ_naturality_left a.unmop.unmop.obj.toFunctor (f.hom.hom.app x) m)
  have h : IsModuleNatTrans D i.hom := by
    intro b H
    apply Quiver.Hom.unmop_inj
    apply Quiver.Hom.unmop_inj
    apply ObjectProperty.hom_ext
    apply ModuleFunctor.Hom.ext
    ext x
    let V := H.obj.toFunctor.obj (b.unmop.unmop.obj.toFunctor.obj x)
    let T := a.unmop.unmop.obj.toFunctor
    change (𝟙 _ ≫ 𝟙 _) ≫ μₗ T V m =
      μₗ T V m ≫ 𝟙 _ ≫ T.map (𝟙 _ ≫ 𝟙 _)
    simp
  exact ObjectProperty.isoMk _ (ModuleFunctor.isoMk i h (h.inv i))

end CatLib.DualModuleCategory
