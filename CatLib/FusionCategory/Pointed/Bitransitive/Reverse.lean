/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-22 10:18:15 +08:00
-/
module

public import CatLib.Models.GradedVec.InversionMonoidal
public import CatLib.FusionCategory.Pointed.TwistRigidity
public import CatLib.FusionCategory.ReverseTensor

/-! # Canonical equivalence with the reversed tensor product -/

@[expose] public section
noncomputable section
namespace CatLib.TwistedGradedVec
open CategoryTheory MonoidalCategory MonoidalOpposite GradedVec SubgroupDatum
open scoped Classical
universe u
variable (k G : Type u) [Field k] [Group G]
attribute [local instance] FusionCategory.reverseTensor
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 850000
local notation "V" => Untwisted k G
local notation "L" => homogeneousLine _ (trivialTwist k G)

/-- Grading inversion with no scalar twist of the interchange. -/
def inversion : V ≌ (V)ᴹᵒᵖ :=
  (show V ≌ V from reindex (Equiv.inv G)).trans (mopEquiv V)

local notation "F" => Equivalence.functor (inversion k G)

instance : (F).Linear k where
  map_smul _ _ := rfl

def invTensor (X Y : V) : (F).obj X ⊗ (F).obj Y ≅ (F).obj (X ⊗ Y) :=
  (ObjectProperty.isoMk (GradedVec.IsFinite k G) (Reverse.swap X.obj Y.obj)).mop

def invUnit : 𝟙_ (V)ᴹᵒᵖ ≅ (F).obj (𝟙_ (V)) :=
  (ObjectProperty.isoMk (GradedVec.IsFinite k G) Reverse.unit).mop

instance : (F).Monoidal := Functor.CoreMonoidal.toMonoidal {
  εIso := invUnit k G
  μIso := invTensor k G
  μIso_hom_natural_left := by
    intro X Y f Z
    apply Quiver.Hom.unmop_inj
    apply ObjectProperty.hom_ext (GradedVec.IsFinite k G)
    exact Reverse.natural_left f.hom Z.obj
  μIso_hom_natural_right := by
    intro X Y Z f
    apply Quiver.Hom.unmop_inj
    apply ObjectProperty.hom_ext (GradedVec.IsFinite k G)
    exact Reverse.natural_right Z.obj f.hom
  associativity := by
    intro X Y Z
    apply Quiver.Hom.unmop_inj
    apply ObjectProperty.hom_ext (GradedVec.IsFinite k G)
    exact Reverse.assoc X.obj Y.obj Z.obj
  left_unitality := by
    intro X
    apply Quiver.Hom.unmop_inj
    apply ObjectProperty.hom_ext (GradedVec.IsFinite k G)
    exact Reverse.left_unit X.obj
  right_unitality := by
    intro X
    apply Quiver.Hom.unmop_inj
    apply ObjectProperty.hom_ext (GradedVec.IsFinite k G)
    exact Reverse.right_unit X.obj }

def inversionLine (a : G) : (F).obj (L a) ≅ mop (L a⁻¹) := by
  apply (mopFunctor (V)).mapIso
  apply ObjectProperty.isoMk
  apply Discrete.natIso
  rintro ⟨b⟩
  by_cases h : a⁻¹ = b
  · have e : a = b⁻¹ := by rw [← h,inv_inv]
    exact eqToIso (congrArg (fun x => (line k a).obj.obj ⟨x⟩) e.symm) ≪≫
      lineSelf k a ≪≫ (lineSelf k a⁻¹).symm ≪≫
      eqToIso (congrArg (fun x => (line k a⁻¹).obj.obj ⟨x⟩) h)
  · have ne : a ≠ b⁻¹ := fun e => h (by rw [e,inv_inv])
    let := line_off (k := k) ne
    let := line_off (k := k) h
    exact (LinearEquiv.ofSubsingleton (R := k) ((eval k b⁻¹).obj (line k a))
      ((eval k b).obj (line k a⁻¹))).toModuleIso

end CatLib.TwistedGradedVec
