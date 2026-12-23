/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-24 02:38:15 +08:00
-/
module

public import CatLib.Models.GradedVec.Twist.SubgroupAlgebra

/-! # Transport of a subgroup algebra under a gauge transformation -/

public section
namespace CatLib.GradedVec.SubgroupAlgebra
open CategoryTheory MonoidalCategory TwistedGradedVec
open scoped Classical
universe u
variable {k G : Type u} [Field k] [Group G] {H : Subgroup G} (finite : (H : Set G).Finite)
  {ψ φ : H → H → kˣ} {ω v : G → G → G → kˣ}
  (h : IsAssociatorCocycle ω) (l : IsAssociatorCocycle v)
  (p : IsSubgroupAlgebraCochain ω H ψ) (s : IsSubgroupAlgebraCochain v H φ)
attribute [local instance] diagramConvolution diagramConvolutionPreadditive diagramConvolutionLinear
set_option backward.isDefEq.respectTransparency false

/-- On the image algebra, the tensorator multiplies the product by its restriction to H. -/
theorem gauge_algebra {j : G → G → kˣ} (e : IsAssociatorGauge ω v j)
    (r : ∀ a b : H, ψ a b * j a b = φ a b) :
    letI := gaugeMonoidal h l e
    (changeTwist h l).functor.mapMon.obj (algebra H finite ψ p h) = algebra H finite φ s l := by
  let := gaugeMonoidal h l e
  let V := (supportedLines k (H : Set G) finite).obj
  let X := (algebra H finite φ s l).X
  let m : MonObj X := ((changeTwist h l).functor.mapMon.obj (algebra H finite ψ p h)).mon
  change @Mon.mk _ _ _ X m = @Mon.mk _ _ _ X (algebra H finite φ s l).mon
  apply congrArg (@Mon.mk _ _ _ X)
  apply MonObj.ext
  apply ObjectProperty.hom_ext (IsFinite k G)
  change (pairScaleIso j V V).hom ≫ multiplication H finite ψ = multiplication H finite φ
  apply homogeneousTensor_ext
  intro a b x y
  by_cases ha : a ∈ H
  · by_cases hb : b ∈ H
    · simp only [pairScaleIso, NatTrans.comp_app, ModuleCat.comp_apply,
        pairScale_pureTensor, map_smul]
      funext z
      change (j a b : k) * _ = _
      rw [multiplication_apply H finite ψ ha hb, multiplication_apply H finite φ ha hb,
        ← r, Units.val_mul]
      change (j a b : k) * _ = (_ * (j a b : k)) * _ * _
      ac_rfl
    · simp [off_zero H finite hb y]
  · simp [off_zero H finite ha x]

end CatLib.GradedVec.SubgroupAlgebra
