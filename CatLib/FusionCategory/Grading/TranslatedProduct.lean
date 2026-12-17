/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-18 05:25:42 +08:00
-/
module

public import CatLib.FusionCategory.Grading.TranslatedSupport
public import CatLib.TensorCategory.Module.LeftProductComparison

/-! # Homogeneous translation as a relative Deligne product

For every neutral component `N`, the action realizes `C_g ⊠_{C₁} N`
as the translated submodule. The left action is inherited from `C₁`.
-/

@[expose] public section
noncomputable section
namespace CatLib.FusionGrading
open CategoryTheory MonoidalCategory Limits
open scoped Classical
set_option backward.isDefEq.respectTransparency false
universe u v
variable {k : Type*} [Field k] [IsAlgClosed k] {C : Type*} [Category* C] [FusionCategory k C]
    [Fintype (SimpleClass C)] {G : Type*} [Group G] (γ : FusionGrading k C G)
open MonoidalLeftAction
open scoped MonoidalLeftAction
attribute [local instance] Abelian.hasFiniteBiproducts
variable {M : Type*} [Category* M] [Abelian M] [Linear k M] [MonoidalLeftAction C M]
    [LinearModuleCategory C M k] (ss : ∀ m : M, IsFiniteSemisimple m)
attribute [local instance] SubcategoryAction.left SubcategoryAction.submodule neutralFusionCategory
local notation "D" => FusionGrading.component k C γ 1
local notation "S" i:max => simpleActionOrbit (γ.Component 1) i
local notation "N" i:max => neutralSupport γ ss i
variable [∀ t : SimpleClass M, Projective t.rep]
local notation "K" i:max => ObjectProperty.FullSubcategory (N i)
open SubcategoryAction
set_option maxHeartbeats 1100000

theorem neutralBlockLinear [FiniteAbelianCategory k M] (i : SimpleClass M) :
    LinearModuleCategory (γ.Component 1) (K i) k := by
  let := γ.neutralLinear (M := M)
  exact simpleActionOrbit.linearModuleCategory k (V := γ.Component 1) ss i

variable {γ} {g : G} {i j : SimpleClass M} (a : γ.Translates g i j)
local notation "B" => pairing (D) (γ.component k C g) (N i) (N j) (a.action ss)

theorem Translates.rightExact :
    rightExactBalanced (γ.Component 1) (γ.Component g) (K i) (K j) k (B) := by
  constructor
  · intro n
    let := (γ.componentExact g).2
    let F := (γ.component k C g).ι ⋙ actionRight C n.obj
    apply rightExactLinear_of_fullyFaithful k (N j).ι _ F
    refine NatIso.ofComponents (fun _ => Iso.refl _) ?_
    intro X Y f
    change (f.hom ⊵ₗ n.obj) ≫ 𝟙 _ = 𝟙 _ ≫ (f.hom ⊙ₗₘ 𝟙 n.obj)
    simp
  · intro X
    let (m : K i) : Projective m := projective_of_semisimple (simpleSupport.semisimple _ ss) m
    let F := (N i).ι ⋙ actionLeft M X.obj
    let := (exact_of_all_projective F).2
    apply rightExactLinear_of_fullyFaithful k (N j).ι _ F
    refine NatIso.ofComponents (fun _ => Iso.refl _) ?_
    intro n q f
    change (X.obj ⊴ₗ f.hom) ≫ 𝟙 _ = 𝟙 _ ≫ (𝟙 X.obj ⊙ₗₘ f.hom)
    simp

variable [FiniteAbelianCategory k M] (hf : γ.IsFaithful)

/-- The translation functor itself is universal for balanced pairings. -/
def Translates.product : RelativeDeligneTensorProduct.{v,u}
    (C := γ.Component 1) (M := γ.Component g) («N» := K i) (P := K j) k := by
  let := γ.neutralBlockLinear ss i
  let (m : K j) : Projective m := projective_of_semisimple (simpleSupport.semisimple _ ss) m
  let R : RightExactBalancedFunctor (γ.Component 1) (γ.Component g) (K i) (K j) k :=
    ⟨B, a.rightExact ss⟩
  let w := pairEvaluations (D) (γ.component k C g) (N i) (N j) (a.action ss)
    γ.neutral_rightDual_tensor (ModuleInternalHom.fusionWitness (C := γ.Component 1) k)
  apply BalancedBifunctor.Evaluations.relativeProduct (R := R) w
  intro p
  obtain ⟨X,n,⟨r⟩⟩ := a.dense ss hf p
  exact ⟨(X,n), ⟨⟨(N j).homMk r.i, (N j).homMk r.r, (N j).hom_ext r.retract⟩⟩⟩

def Translates.slices :
    (a.product.{v,u} ss hf).tensor.obj.LeftSlices (γ.Component 1) :=
  SubcategoryAction.slices (D) (γ.component k C g) (N i) (N j) (a.action ss)

@[simp] theorem Translates.product_obj (X : γ.Component g) (n : K i) :
    ((a.product.{v,u} ss hf).tensor.obj.toFunctor.obj (X,n)).obj = X.obj ⊙ₗ n.obj := rfl

end CatLib.FusionGrading
