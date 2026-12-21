/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-21 11:34:51 +08:00
-/
module

public import CatLib.TensorCategory.Module.TranslationTensor
public import CatLib.TensorCategory.Module.LeftProductComparison
public import CatLib.TensorCategory.Module.RegularModuleFunctors

/-! # Extending a module endofunctor through an inverse pairing -/

@[expose] public section
noncomputable section
namespace CatLib
open CategoryTheory MonoidalCategory MonoidalLeftAction MonoidalOpposite Limits
open DualModuleCategory
open scoped MonoidalLeftAction MonoidalRightAction CategoryTheory.Prod
attribute [local instance] FiniteTensorCategory.reverseTensor monoidalOppositeLeftAction
attribute [local instance] endofunctorMonoidalCategory
set_option maxHeartbeats 1400000
set_option maxRecDepth 4700
set_option synthInstance.maxSize 4096
set_option backward.isDefEq.respectTransparency false

universe u v
variable {k : Type*} [Field k] {C D M N : Type u}
    [Category.{v} C] [Category.{v} D] [Category.{v} M] [Category.{v} N]
    [FiniteTensorCategory k C] [FiniteTensorCategory k D]
    [Abelian M] [Linear k M] [Abelian N] [Linear k N]
    [MonoidalLeftAction C M] [MonoidalRightAction D M]
    [MonoidalLeftAction D N] [MonoidalRightAction C N]
    [b : BimoduleCategory C D M] [d : BimoduleCategory D C N]
    (p : InverseBimoduleCategories.{v,u} k C D M N)
namespace InverseBimoduleCategories
local notation "S" => p.right.toRelativeDeligneTensorProduct
local notation "B" => p.right.tensor.obj
open Functor.LaxRightLinear Functor.RightLinear

/-- Descend the left D-action on the functor (n,m) ↦ n ⊠ F(m).
On D this realizes right tensoring by a single object, independently of n. -/
theorem slice_translation (F : RightExactModuleFunctor C M M k) :
    ∃ Z : D, ∀ n : N, Nonempty (F.obj.toFunctor ⋙ (B).second n ≅
      MonoidalRightAction.actionRight M Z ⋙ (B).second n) := by
  let I := ModuleFunctor.id Cᴹᵒᵖ N
  have hi : rightExactLinear k N N I.toFunctor :=
    ⟨inferInstanceAs (PreservesFiniteColimits (𝟭 N)), inferInstanceAs ((𝟭 N).Linear k)⟩
  let U := (BalancedBifunctor.restrictInputs k I F.obj hi F.property).obj p.right.tensor
  let J := (S).lift U
  let e := (S).liftIso U
  let a : (B).LeftSlices D := {
    leftLinear := p.right.outer.leftLinear
    left_naturality := p.right.outer.left_naturality
    balance_left := p.right.outer.balance_left }
  have l (X : D) : rightExactLinear k D D (actionLeft D X) :=
    ⟨inferInstanceAs (PreservesFiniteColimits (tensorLeft X)),inferInstanceAs ((tensorLeft X).Linear k)⟩
  obtain ⟨lin,_⟩ := BalancedBifunctor.LeftSlices.exists_pair_left (T := S) a
    (a.pullFunctor (U := S) F.obj) J.obj J.property e l l
  let H : ModuleFunctor D D D := { toFunctor := J.obj, linear := lin }
  let Z := J.obj.obj (𝟙_ D)
  let j : MonoidalRightAction.actionRight D Z ≅ J.obj :=
    ModuleFunctor.forget.mapIso (ModuleFunctor.regularComparison H)
  refine ⟨Z,fun n => ?_⟩
  let A := (B).second n
  let t : A ⋙ J.obj ≅ F.obj.toFunctor ⋙ A :=
    NatIso.ofComponents (fun m => (BalancedBifunctor.forget.mapIso e).app (n,m))
      (fun {_ _} f => e.hom.hom.naturality (𝟙 n ×ₘ f))
  let : A.RightLinear D := p.right.outer.rightLinear n
  let r : A ⋙ MonoidalRightAction.actionRight D Z ≅ MonoidalRightAction.actionRight M Z ⋙ A :=
    NatIso.ofComponents (fun m => μᵣIso A m Z) (fun {_ _} f => μᵣ_naturality_left A f Z)
  exact ⟨t.symm ≪≫ Functor.isoWhiskerLeft A j.symm ≪≫ r⟩

variable [LinearModuleCategory C M k]

/-- Testing the pairing by the opposite pairing gives back a left translation. -/
theorem slice_test (m : M) (n : N) :
    ∃ H : D ⥤ M, Nonempty ((B).second n ⋙ H ≅
      actionLeft M (p.left.tensor.obj.toFunctor.obj (m,n))) := by
  let F := p.left.tensor.obj.second m
  let : F.RightLinear C := p.left.outer.rightLinear m
  let W : RightExactBalancedFunctor C C M M k :=
    ⟨_, BalancedBifunctor.rightExact_leftAction C M k
      (fun a => ⟨LinearModuleCategory.rightExact_right (k := k) a,
        LinearModuleCategory.linear_right (k := k) a⟩)
      (fun X => ⟨(actionLeft_exact X).2,LinearModuleCategory.linear_left (k := k) X⟩)⟩
  let U := (BalancedBifunctor.restrictRightExact k (ModuleFunctor.ofRight (C := C) F)
    (p.left.tensor.property.2 m)).obj W
  let e := BalancedBifunctor.forget.mapIso ((S).liftIso U)
  refine ⟨((S).lift U).obj,⟨NatIso.ofComponents (fun a => e.app (n,a)) ?_⟩⟩
  intro a a' f
  have w := e.hom.naturality (𝟙 n ×ₘ f)
  change ((S).lift U).obj.map (((B).second n).map f) ≫ e.hom.app (n,a') =
    e.hom.app (n,a) ≫ (F.map (𝟙 n) ⊙ₗₘ f) at w
  erw [F.map_id, id_actionHom] at w
  exact w

end InverseBimoduleCategories
end CatLib
