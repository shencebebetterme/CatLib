/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-22 02:14:41 +08:00
-/
module

public import CatLib.TensorCategory.Grading.Clifford.Theorem
public import CatLib.TensorCategory.Module.FreeBalanced.RightExact

/-! # Exactness and the relative Deligne product for a transitive grading -/
@[expose] public section
noncomputable section
namespace CatLib.TensorGrading
open CategoryTheory Category Limits MonoidalCategory MonoidalLeftAction
open scoped MonoidalLeftAction ZeroObject
attribute [local instance] Abelian.hasFiniteBiproducts
set_option backward.isDefEq.respectTransparency false
variable {G C M : Type*} [Group G] [Category* C] [Abelian C] [MonoidalCategory C]
  [Category* M] [Abelian M] [MonoidalLeftAction C M]
  {γ : TensorGrading G C} {g h : G} {X Y : C} {m n : M}

variable {P Q : Topologizing M}

variable {I : Type*} [MulAction G I] {x y z : I}


attribute [local instance] SubcategoryAction.left SubcategoryAction.right SubcategoryAction.submodule
open Functor.LaxLeftLinear Functor.LeftLinear
open scoped CategoryTheory.Prod
set_option maxHeartbeats 1200000
set_option quotPrecheck false
variable [MonoidalPreadditive C] [∀ m : M, (actionRight C m).Additive]
    (s : γ.Strong) (W : GradedModule γ I M) (x : I)

variable (k : Type*) [Field k] [Linear k C] [Linear k M]
    [∀ X : C, (actionLeft M X).Additive]
    [∀ X : C, (actionLeft M X).Linear k] [∀ m : M, (actionRight C m).Linear k]
    [∀ X : C, PreservesFiniteColimits (actionLeft M X)]
    [∀ m : M, PreservesFiniteColimits (actionRight C m)]
local notation "A" => (γ.sector x x).obj.FullSubcategory
local notation "P₀" => (W.part x).obj

instance exact_inclusion_left (P : Topologizing M) : PreservesFiniteLimits P.obj.ι := by
  have := P.obj.preservesKernels_ι
  exact Functor.preservesFiniteLimits_of_preservesKernels _

def GradedModule.secondIso (X : C) :
    (P₀).ι ⋙ actionLeft M X ≅ (W.pair x).second X :=
  NatIso.ofComponents (fun _ => Iso.refl _) (by
    intro n p f
    rw [Iso.refl_hom,Iso.refl_hom,id_comp,comp_id,GradedModule.second_map]
    rfl)

theorem GradedModule.rex : rightExactBalanced (A) C (P₀).FullSubcategory M k (W.pair x) := by
  constructor
  · intro n
    let e : actionRight C n.obj ≅ (W.pair x).first n := NatIso.ofComponents (fun _ => Iso.refl _)
      (by intro X Y f; rw [Iso.refl_hom,Iso.refl_hom,id_comp,comp_id,GradedModule.first_map])
    exact ⟨preservesFiniteColimits_of_natIso e,((W.bilinear x k).1 n).2⟩
  · intro X
    exact ⟨preservesFiniteColimits_of_natIso (W.secondIso x X),((W.bilinear x k).2 X).2⟩

namespace Strong
variable [MulAction.IsPretransitive G I]

instance pull_right (y : I) : PreservesFiniteColimits (s.splitting W x y).R := by
  have : PreservesFiniteColimits ((s.splitting W x y).R ⋙ (P₀).ι) :=
    inferInstanceAs (PreservesFiniteColimits
      ((W.part y).obj.ι ⋙ actionLeft M (s.back (Crossed.rep G x y))))
  exact preservesFiniteColimits_of_reflects_of_preserves _ (P₀).ι

instance pull_left [∀ X : C, PreservesFiniteLimits (actionLeft M X)] (y : I) :
    PreservesFiniteLimits (s.splitting W x y).R := by
  have : PreservesFiniteLimits ((s.splitting W x y).R ⋙ (P₀).ι) :=
    inferInstanceAs (PreservesFiniteLimits
      ((W.part y).obj.ι ⋙ actionLeft M (s.back (Crossed.rep G x y))))
  exact preservesFiniteLimits_of_reflects_of_preserves _ (P₀).ι

universe u v

def induction : RelativeDeligneTensorProduct.{v,u} (C := A) (M := C)
    (N := (P₀).FullSubcategory) (P := M) k where
  tensor := ⟨_,W.rex x k⟩
  universal Z _ _ _ := by
    apply BalancedBifunctor.rex_of_linear _ (s.product W x k Z)
    intro F _ h
    exact BalancedBifunctor.Splitting.rightExact W.decomposition (s.splitting W x) F
      (fun X => (h.2 X).1)

def inductionSlices : (s.induction.{v,u} W x k).tensor.obj.LeftSlices C := W.slices x

end Strong
end CatLib.TensorGrading
