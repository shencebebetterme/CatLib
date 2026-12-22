/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-22 12:13:14 +08:00
-/
module

public import CatLib.FusionCategory.Pointed.Classical.Involutions
public import CatLib.TensorCategory.Tannaka.RepresentationGroup
public import CatLib.TensorCategory.Tannaka.Uniqueness

/-! # Reconstructing the group from a diagonal copy of its representation category -/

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

open DoubleTriple
open scoped IsMulCommutative
variable (H : Subgroup G) [H.Normal] [IsMulCommutative H]
local notation "P" => diagonal kˣ H
local notation "n₀" => trivial_normalized (𝕜 := k) G

open Tannaka FusionCenter FiniteGroupRepresentations
attribute [local instance] Abelian.hasFiniteBiproducts centerRigid fusionCategory_center
  FusionCategory.center braidedFusionCenter
set_option synthInstance.maxSize 4096
variable [Fintype G]
local notation "R" => DoubleTriple.regularObject (P) (h₀) (n₀)
local notation "L" => DoubleTriple.subcategory (P) (h₀)
local notation "Rep" => FDRep k G

variable (F : FDRep k G ⥤ Center (Untwisted k G)) [F.Braided]
    (mem : ∀ X, (diagonal kˣ H).objects (trivialTwist k G) (F.obj X))

omit [Fintype G] in
include mem in
theorem restricted {g : G} {χ : G → kˣ} (one : χ 1 = 1)
    (mul : ∀ a ∈ H, ∀ b ∈ H, χ (a*b) = χ a * χ b) :
    NatTrans.IsMonoidal (CategoryTheory.Functor.whiskerLeft F (shift g χ)) where
  unit := by
    rw [comp_ε,CategoryTheory.Functor.whiskerLeft_app,Category.assoc,(shift g χ).naturality,
      ← Category.assoc,shift_unit g χ one]
  tensor X Y := by
    simp only [comp_μ F,CategoryTheory.Functor.whiskerLeft_app]
    rw [Category.assoc,(shift g χ).naturality,← Category.assoc,
      shift_tensor g χ _ _ (fun a b ha hb =>
        mul a (mem X a ha).choose b (mem Y b hb).choose),Category.assoc]

variable [IsAlgClosed k] [CharZero k] [F.Additive] [F.Linear k] [F.Faithful]

include mem in
theorem recover :
    Nonempty (TensorAut (F ⋙ fiber k G) ≃* G) := by
  let := symmetricFusionStructure k G
  let (X : Rep) : Projective X :=
    projective_of_semisimple (IsMultifusionCategory.semisimple (k := k)) X
  let E : Rep ≌ Rep := CategoryTheory.Equivalence.refl
  let W := Action.forget (FGModuleCat k) G ⋙ (ModuleCat.isFG k).ι
  let : (forgetUnit k).Additive := ⟨by intros; rfl⟩
  let : (forgetUnit k).Linear k := ⟨by intros; rfl⟩
  let B := F ⋙ (A)
  have hW : IsFiberFunctorBase k W := by
    have ex := exact_of_all_projective W
    exact ⟨inferInstance,inferInstance,ex.1,ex.2,fun X =>
      inferInstanceAs (FiniteDimensional k (E.functor.obj X))⟩
  have hB : IsFiberFunctorBase k B := by
    have ex := exact_of_all_projective B
    exact ⟨inferInstance,inferInstance,ex.1,ex.2,fun X =>
      ((functor (f₀)).obj (F.obj X).1).property.2 1⟩
  have hf : CommonFlip B W := by
    intro X Y
    refine ⟨(β_ X Y).hom,?_,CategoryTheory.Functor.LaxBraided.braided (F := W) X Y⟩
    unfold B
    rw [comp_μ F,comp_μ F,CategoryTheory.Functor.comp_map F,Category.assoc,
      ← CategoryTheory.Functor.map_comp,CategoryTheory.Functor.LaxBraided.braided,
      CategoryTheory.Functor.map_comp (A),← Category.assoc,Total.flip (k := k) H (mem X) (mem Y),Category.assoc]
    rfl
  obtain ⟨i,hi⟩ := hf.exists_monoidalIso hB hW
  let f : LaxMonoidalFunctor.of B ≅ LaxMonoidalFunctor.of W := LaxMonoidalFunctor.isoMk i
  exact ⟨(Aut.autMulEquivOfIso f).trans (actionAutEquiv E).symm⟩

end CatLib.GradedVec.Total