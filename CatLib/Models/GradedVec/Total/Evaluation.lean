/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-22 12:06:23 +08:00
-/
module

public import CatLib.Models.GradedVec.Twist.Pushforward
public import CatLib.FusionCategory.Pointed.TwistRigidity

/-! # Tensor evaluation for the trivial grading -/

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

variable (k) in
abbrev forgetUnit : (V Unit) ⥤ ModuleCat k := eval k (1 : Unit)

def product (X Y : D Unit) : X.obj ⟨1⟩ ⊗ Y.obj ⟨1⟩ ≅ (X ⊗ Y).obj ⟨1⟩ := by
  let i := convolutionι X Y 1 1 1 rfl
  suffices h : Function.Surjective i by
    let e := LinearEquiv.ofBijective i.hom ⟨convolutionι_injective X Y rfl,h⟩
    exact { hom := i, inv := ModuleCat.ofHom e.symm.toLinearMap
            hom_inv_id := ModuleCat.hom_ext (LinearMap.ext e.left_inv)
            inv_hom_id := ModuleCat.hom_ext (LinearMap.ext e.right_inv) }
  intro v
  change v ∈ LinearMap.range i.hom
  induction v using convolution_induction X Y 1 with
  | zero => exact Submodule.zero_mem _
  | add x y h l => exact Submodule.add_mem _ h l
  | pure a b p x y => cases a; cases b; exact ⟨x ⊗ₜ[k] y,rfl⟩

local notation "w" => (fun _ _ _ : Unit => (1 : kˣ))
local notation "F" => forgetUnit k

instance : (forgetUnit k).Monoidal := Functor.CoreMonoidal.toMonoidal {
  εIso := (convolutionUnitAtOne k Unit).symm
  μIso X Y := product X.obj Y.obj
  μIso_hom_natural_left := fun t Z => convolutionι_whiskerRight t.hom Z.obj 1 1 1 rfl |>.symm
  μIso_hom_natural_right := fun Z t => convolutionι_whiskerLeft Z.obj t.hom 1 1 1 rfl |>.symm
  associativity := by
    intro X Y Z
    apply ModuleCat.MonoidalCategory.tensor_ext₃'
    intro x y z
    change (twistAssociator w X.obj Y.obj Z.obj).hom.app ⟨1⟩
      (pureTensor (X.obj ⊗ Y.obj) Z.obj rfl (pureTensor X.obj Y.obj rfl x y) z) =
      pureTensor X.obj (Y.obj ⊗ Z.obj) rfl x (pureTensor Y.obj Z.obj rfl y z)
    rw [twistAssociator_hom_pureTensor,Units.val_one,one_smul]
  left_unitality := by
    intro X
    apply (cancel_epi (λ_ ((F).obj X)).inv).mp
    rw [Iso.inv_hom_id]
    apply ModuleCat.hom_ext
    ext x
    change x = (twistLeftUnitor w X.obj).hom.app ⟨1⟩
      (pureTensor _ _ rfl (unitVector (a := (1 : Unit)) rfl) x)
    have e := congr($(NatTrans.congr_app (twistLeftUnitor w X.obj).inv_hom_id (Discrete.mk 1)) x)
    simpa only [NatTrans.comp_app,ModuleCat.comp_apply,twistLeftUnitor_inv_vector _ _ rfl,
      Units.val_one,one_smul,NatTrans.id_app,ModuleCat.id_apply] using e.symm
  right_unitality := by
    intro X
    apply (cancel_epi (ρ_ ((F).obj X)).inv).mp
    rw [Iso.inv_hom_id]
    apply ModuleCat.hom_ext
    ext x
    change x = (twistRightUnitor w X.obj).hom.app ⟨1⟩
      (pureTensor _ _ rfl x (unitVector (a := (1 : Unit)) rfl))
    have e := congr($(NatTrans.congr_app (twistRightUnitor w X.obj).inv_hom_id (Discrete.mk 1)) x)
    simpa only [NatTrans.comp_app,ModuleCat.comp_apply,twistRightUnitor_inv_vector _ _ rfl,inv_one,
      Units.val_one,one_smul,NatTrans.id_app,ModuleCat.id_apply] using e.symm }

end CatLib.GradedVec.Total