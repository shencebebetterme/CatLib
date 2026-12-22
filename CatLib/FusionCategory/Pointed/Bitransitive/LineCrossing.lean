/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-22 10:41:36 +08:00
-/
module

public import CatLib.FusionCategory.Pointed.Bitransitive.Actions
public import CatLib.Models.GradedVec.Twist.ConjugationReconstruction
public import CatLib.TensorCategory.Module.ReturnCrossing

/-! # Half-braidings and the flip on two commuting homogeneous lines -/

@[expose] public section
noncomputable section
namespace CatLib.TwistedGradedVec
open CategoryTheory MonoidalCategory GradedVec SubgroupDatum
open scoped Classical
universe u
variable {k G Γ : Type u} [Field k] [Group G] [Group Γ]
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 950000
set_option maxRecDepth 4096
set_option synthInstance.maxSize 4096
local notation "T" => Untwisted k Γ
local notation "V" => Untwisted k G
local notation "L" => homogeneousLine _ (trivialTwist k G)
local notation "D" => homogeneousLine _ (trivialTwist k Γ)

namespace Axes
open MonoidalLeftAction Functor.LaxMonoidal Functor.OplaxMonoidal
open scoped MonoidalLeftAction
attribute [local instance] diagramConvolution diagramConvolutionPreadditive diagramConvolutionLinear
local instance : MonoidalCategoryStruct (Discrete G ⥤ ModuleCat k) :=
  (diagramConvolution k G).toMonoidalCategoryStruct
local instance : MonoidalCategoryStruct (Discrete Γ ⥤ ModuleCat k) :=
  (diagramConvolution k Γ).toMonoidalCategoryStruct
variable (l : G →* Γ) {a b : G}
local notation "F" => Pushforward.twisted l _ (trivialTwist k Γ)

def plain (X Y : V) : X ⊗ Y ⟶ Y ⊗ X :=
  ObjectProperty.homMk (Interchange.flip X.obj Y.obj)

theorem crossing (Z : Center (V)) (e : a*b=b*a) (v : Z.1.obj.obj ⟨a⟩) :
    (show L a ⟶ Z.1 from fromLine v) ▷ L b ≫ (Z.2.β (L b)).hom =
      plain (L a) (L b) ≫ L b ◁ (show L a ⟶ Z.1 from fromLine (centralTransport Z b e v)) := by
  apply tensorLine_hom_ext
  intro w
  change (Z.2.β (L b)).hom.hom.app _ (((fromLine v).hom ▷ (L b).obj).app _ w) =
    ((L b).obj ◁ (fromLine (centralTransport Z b e v)).hom).app _
      ((Interchange.flip _ _).app _ w)
  unfold w
  erw [whiskerRight_pureTensor,fromLine_vector,centralTransport_pure Z (L b) e,
    Interchange.flip_pure _ _ _ e,whiskerLeft_pureTensor,fromLine_vector]

open Pushforward in
theorem push_plain (e : a*b=b*a) :
    μ (F) (L a) (L b) ≫ (F).map (plain (L a) (L b)) ≫ δ (F) (L b) (L a) =
      plain ((F).obj (L a)) ((F).obj (L b)) := by
  apply ObjectProperty.hom_ext
  change Pushforward.tensorHom l (L a).obj (L b).obj ≫ (diagram l).map (Interchange.flip _ _) ≫
    tensorInv l (L b).obj (L a).obj = Interchange.flip _ _
  apply Pushforward.tensor_ext
  intro i j x y t
  by_cases hi : a=i
  · subst i
    by_cases hj : b=j
    · subst j
      have q : l a * l b = l b * l a := by rw [← map_mul,← map_mul,e]
      unfold t
      rw [NatTrans.comp_app,NatTrans.comp_app,ModuleCat.comp_apply,ModuleCat.comp_apply,
        tensorHom_pure,map_inj,Interchange.flip_pure _ _ _ e,tensorInv_pure,
        Interchange.flip_pure _ _ _ q]
    have z : y = 0 := (line_off k hj).elim _ _
    simp [t,z]
  have z : x = 0 := (line_off k hi).elim _ _
  simp [t,z]


variable {M : Type*} [Category* M] [MonoidalLeftAction (Untwisted k Γ) M]
    {r : G →* Γ} (comm : ∀ x y, l x * r y = r y * l x)
include comm in
theorem act_plain (m : M) (e : a*b=b*a) :
    letI := (axes k l r comm).leftAction M
    (αₗ (L a) (L b) m).inv ≫ plain (L a) (L b) ⊵ₗ m ≫ (αₗ (L b) (L a) m).hom =
      (αₗ ((F).obj (L a)) ((F).obj (L b)) m).inv ≫
        plain ((F).obj (L a)) ((F).obj (L b)) ⊵ₗ m ≫
          (αₗ ((F).obj (L b)) ((F).obj (L a)) m).hom := by
  let := (axes k l r comm).leftAction M
  rw [← push_plain l e,comp_actionHomLeft,comp_actionHomLeft]
  change ((αₗ ((F).obj (L a)) ((F).obj (L b)) m).inv ≫ μ (F) (L a) (L b) ⊵ₗ m) ≫
    (F).map (plain (L a) (L b)) ⊵ₗ m ≫ δ (F) (L b) (L a) ⊵ₗ m ≫
      (αₗ ((F).obj (L b)) ((F).obj (L a)) m).hom = _
  simp only [Category.assoc]

end Axes
end CatLib.TwistedGradedVec
