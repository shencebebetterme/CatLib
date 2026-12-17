/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-07 21:10:43 +08:00
-/
module

public import CatLib.TensorCategory.Basic

public import CatLib.FusionCategory.Sphericalization.SignTwistMoments
public import CatLib.FusionCategory.Indicators.HigherIndicator

/-! # The higher indicators of the sign object in a sphericalization

Odd tensor powers of the sign are isomorphic to the sign itself. They have
no maps from the tensor unit. Even powers have normalized induction trace
minus one by the sign permutation on the center.
-/

@[expose] public section
noncomputable section
namespace CatLib
open CategoryTheory CategoryTheory.MonoidalCategory CatLib FusionCenter SelfDualSphericalization
set_option backward.isDefEq.respectTransparency false

section
variable {A : Type*} [Category* A] [MonoidalCategory A]

/-- Every odd tensor power of an order-two object is isomorphic to it. -/
def oddTensorPowerIso (V : A) (e : V ⊗ V ≅ 𝟙_ A) :
    (n : ℕ) → tensorPowerObject V (2*n+1) ≅ V
  | 0 => ρ_ V
  | n+1 => by
    rw [show 2*(n+1)+1 = (2*n+1)+1+1 by omega]
    exact (α_ V V _).symm ≪≫ whiskerRightIso e _ ≪≫ λ_ _ ≪≫ oddTensorPowerIso V e n
end

namespace SelfDualSphericalization
attribute [local instance] monoidal abelian coverRigid coverMonoidalPreadditive coverFusion coverFusionCategory centerRigid
variable {C : Type*} [Category* C] [FusionCategory ℂ C]
    (sd : SelfDualSimples C) [Fintype (SimpleClass (Cover sd))]
    [IsFusionCategory ℂ (Center (Cover sd))]

/-- In every odd degree, the twist trace on the induction of the negative
unit vanishes. This proves the odd assertion in Lemma 3.1 directly from
the rotation trace on invariant tensors. -/
theorem inductionTwistTrace_sign_odd (n : ℕ) :
    let r := ribbonCenterOfSpherical ℂ (coverPivotal sd) (coverPivotal_spherical sd)
    inductionTwistTrace r ((simpleClasses sd) (true,fusionUnitClass ℂ)) (2*n+1) = 0 := by
  intro r
  let p := coverPivotal sd
  let M := (simpleClasses sd) (true,fusionUnitClass ℂ)
  let T := (M.repᘁ : Cover sd)
  let iso : T ≅ signObject sd := (cover_selfDual sd M.rep).some.symm ≪≫ negativeUnitRepIso sd
  let sq : T ⊗ T ≅ 𝟙_ (Cover sd) := tensorIso iso iso ≪≫ signObject_square sd
  let V := tensorPowerObject T (2*n+1)
  let toSign : V ≅ signObject sd := oddTensorPowerIso T sq n ≪≫ iso
  let : Simple V := Simple.of_iso (toSign ≪≫ (negativeUnitRepIso sd).symm)
  let : Simple (𝟙_ (Cover sd)) := FusionCategory.simpleUnit ℂ
  have separate : ¬Nonempty (𝟙_ (Cover sd) ≅ V) := by
    rintro ⟨e⟩
    have he := congrArg (TensorCategory.unitEndEquiv (k := ℂ) (C := Cover sd)).symm
      (pivotalDimension_iso p (e ≪≫ toSign))
    change pivotalDimension ℂ p (𝟙_ (Cover sd)) = pivotalDimension ℂ p (signObject sd) at he
    rw [pivotalDimension_unit,signObject_dimension] at he
    norm_num at he
  have dim : Module.finrank ℂ (𝟙_ (Cover sd) ⟶ V) = 0 := by
    simpa [separate] using finrank_hom_simple_simple ℂ (𝟙_ (Cover sd)) V
  let : Subsingleton (𝟙_ (Cover sd) ⟶ V) := Module.finrank_zero_iff.mp dim
  let Z := centralInductionObj ℂ M.rep
  change ribbonTrace ℂ r Z (End.of (r.θ.hom.app Z)^(2*n+1)).asHom = 0
  rw [induction_twist_trace_rotation p (coverPivotal_spherical sd) r (centerBraidingTwist_induced p)]
  have zero : cyclicRotationLinear ℂ p T (2*n) = 0 := Subsingleton.elim _ _
  rw [zero,map_zero,mul_zero]

end SelfDualSphericalization
end CatLib
