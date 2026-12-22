/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-22 12:10:36 +08:00
-/
module

public import CatLib.Models.GradedVec.Total.Fiber
public import CatLib.Models.GradedVec.Twist.ConjugationTensor
public import CatLib.Models.GradedVec.Twist.CentralUnit
public import CatLib.Models.GradedVec.Twist.DoubleSubcategory

/-! # Weighted transport on the total space of a central object -/

@[expose] public section
noncomputable section
namespace CatLib.GradedVec.Total
open CategoryTheory MonoidalCategory Pushforward
open scoped TensorProduct Classical
attribute [local instance] diagramConvolution diagramConvolutionLinear diagramConvolutionPreadditive
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 900000
set_option maxRecDepth 4096
variable {k G : Type} [Field k] [Group G]
local notation "V" I => TwistedGradedVec (fun _ _ _ : I => (1 : kˣ)) (TwistedGradedVec.SubgroupDatum.trivialTwist k I)
local notation "D" I => Discrete I ⥤ ModuleCat k
local instance (Γ : Type) [Group Γ] : MonoidalCategoryStruct (D Γ) :=
  (diagramConvolution k Γ).toMonoidalCategoryStruct

open TwistedGradedVec SubgroupDatum Functor.LaxMonoidal
local notation "f₀" => (1 : G →* Unit)
local notation "w" => (fun _ _ _ : Unit => (1 : kˣ))
local notation "U" => Untwisted k G
local notation "C" => Center (Untwisted k G)
open ConjugationAction
local notation "A" => fiber k G
local notation "h₀" => trivialTwist k G

variable (g : G) (χ : G → kˣ)

def step (X : C) : (A).obj X ⟶ (A).obj X :=
  desc (f₀) X.1.obj (fun a _ => (χ a : k) •
    (ModuleCat.ofHom (centralTransport X g (target_eq a g)).toLinearMap ≫ inc X _))

theorem step_inc (X : C) {a b : G} (p : a*g=g*b) (x : X.1.obj.obj ⟨a⟩) :
    step g χ X (inc X a x) = (χ a : k) • inc X b (centralTransport X g p x) := by
  obtain rfl : b = rightConjugation g a := mul_left_cancel (p.symm.trans (target_eq a g))
  exact desc_inj (f₀) X.1.obj (fun a _ => (χ a : k) •
    (ModuleCat.ofHom (centralTransport X g (target_eq a g)).toLinearMap ≫ inc X _)) rfl x

/-- Transport along g, weighted in the source degree. -/
def shift : fiber k G ⟶ fiber k G where
  app := step g χ
  naturality {X Y} t := by
    apply ext
    intro a x
    rw [ModuleCat.comp_apply,map_inc,ModuleCat.comp_apply,step_inc g χ _ (target_eq a g),
      step_inc g χ _ (target_eq a g),map_smul,map_inc,map_centralTransport]

theorem shift_inc (X : C) {a b : G} (p : a*g=g*b) (x : X.1.obj.obj ⟨a⟩) :
    (shift g χ).app X (inc X a x) = (χ a : k) • inc X b (centralTransport X g p x) := step_inc g χ X p x

theorem shift_tensor (X Y : C)
    (m : ∀ a b, HasFlux X a → HasFlux Y b → χ (a*b) = χ a * χ b) :
    μ (A) X Y ≫ (shift g χ).app (X ⊗ Y) =
      ((shift g χ).app X ⊗ₘ (shift g χ).app Y) ≫ μ (A) X Y := by
  apply ext₂
  intro a b x y
  rcases subsingleton_or_nontrivial (X.1.obj.obj ⟨a⟩) with h|ha
  · rw [Subsingleton.elim x 0,map_zero,TensorProduct.zero_tmul,map_zero,map_zero]
  rcases subsingleton_or_nontrivial (Y.1.obj.obj ⟨b⟩) with h|hb
  · rw [Subsingleton.elim y 0,map_zero,TensorProduct.tmul_zero,map_zero,map_zero]
  have d : (a*b)*g=g*(rightConjugation g a*rightConjugation g b) := by
    rw [mul_assoc,target_eq b g,← mul_assoc,target_eq a g,mul_assoc]
  rw [ModuleCat.comp_apply,tensor_inc _ _ rfl,shift_inc g χ _ d,
    centralTransport_tensor X Y g (target_eq a g) (target_eq b g),ModuleCat.comp_apply,
    ModuleCat.MonoidalCategory.tensorHom_tmul,shift_inc g χ _ (target_eq a g),
    shift_inc g χ _ (target_eq b g),m a b ha hb]
  rw [← TensorProduct.smul_tmul',TensorProduct.tmul_smul]
  rw [map_smul,map_smul,map_smul,tensor_inc _ _ rfl]
  simp only [conjugationCochain,mul_one,div_one,Units.val_one,one_smul,Units.val_mul,smul_smul]

theorem shift_unit (e : χ 1 = 1) :
    ε (A) ≫ (shift g χ).app (𝟙_ C) = ε (A) := by
  apply ModuleCat.hom_ext
  apply LinearMap.ext_ring
  change (shift g χ).app _ (ε (A) (1 : k)) = ε (A) (1 : k)
  have n : IsNormalizedAssociator (fun _ _ _ : G => (1 : kˣ)) := ⟨by intros; rfl, by intros; rfl, by intros; rfl⟩
  rw [unit_inc,shift_inc g χ _ (show 1*g=g*1 by simp),centralTransport_unit n,e,Units.val_one,one_smul]

end CatLib.GradedVec.Total