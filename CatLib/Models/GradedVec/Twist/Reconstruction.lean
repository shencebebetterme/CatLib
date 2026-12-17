/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-10 11:01:50 +08:00
-/
module

public import CatLib.Models.GradedVec.Twist.ScalarUnitors
public import CatLib.CategoryTheory.Linear.ScaleIso

/-! # Reconstructing a tensor functor from graded spaces

For a fully faithful linear functor F on graded spaces, a tensor comparison μ
determines the cocycle ω on homogeneous lines. Multiplying the unit comparison
by the common unitor scalar gives a strong monoidal functor Vec_G^ω ⥤ C.
-/

@[expose] public section
noncomputable section
namespace CatLib
open CategoryTheory CategoryTheory.MonoidalCategory

namespace GradedVec
universe u
variable {k G : Type u} [Field k] [Group G] {C : Type*} [Category* C]
  [MonoidalCategory C] (F : GradedVec k G ⥤ C) [F.Full] [F.Faithful]
  (ε : 𝟙_ C ≅ F.obj (𝟙_ (GradedVec k G))) (μ : curriedTensorPre F ≅ curriedTensorPost F)

/-- F viewed on the category with associator ω extracted from μ. -/
abbrev fromReconstructedTwist :
    TwistedGradedVec (associatorScalar F μ) (associatorScalar_isCocycle F ε μ) ⥤ C := F



include ε in
theorem corrected_assoc (X Y Z : GradedVec k G) :
    ((μ.app X).app Y).hom ▷ F.obj Z ≫ ((μ.app (X ⊗ Y)).app Z).hom ≫ F.map (finiteTwistAssociator (associatorScalar F μ) X Y Z).hom =
      (α_ (F.obj X) (F.obj Y) (F.obj Z)).hom ≫ F.obj X ◁ ((μ.app Y).app Z).hom ≫ ((μ.app X).app (Y ⊗ Z)).hom := by
  rw [← associator_eq_twist F ε μ]
  exact TensorComparison.associativity F μ X Y Z

variable [Preadditive C] [Linear k C] [MonoidalPreadditive C] [MonoidalLinear k C] [F.Linear k]

theorem corrected_left (s : kˣ) (X : GradedVec k G)
    (h : (TensorComparison.leftUnitor F ε μ X).hom = (s : k) • (finiteTwistLeft (associatorScalar F μ) X).hom) :
    (λ_ (F.obj X)).hom = (scaleIsoByUnit s ε).hom ▷ F.obj X ≫ ((μ.app (𝟙_ (GradedVec k G))).app X).hom ≫
      F.map (finiteTwistLeft (associatorScalar F μ) X).hom := by
  rw [TensorComparison.left_unitality F ε μ X, h, F.map_smul]
  simp only [scaleIsoByUnit, MonoidalLinear.smul_whiskerRight, Linear.smul_comp, Linear.comp_smul]

theorem corrected_right (s : kˣ) (X : GradedVec k G)
    (h : (TensorComparison.rightUnitor F ε μ X).hom = (s : k) • (finiteTwistRight (associatorScalar F μ) X).hom) :
    (ρ_ (F.obj X)).hom = F.obj X ◁ (scaleIsoByUnit s ε).hom ≫ ((μ.app X).app (𝟙_ (GradedVec k G))).hom ≫
      F.map (finiteTwistRight (associatorScalar F μ) X).hom := by
  rw [TensorComparison.right_unitality F ε μ X, h, F.map_smul]
  simp only [scaleIsoByUnit, MonoidalLinear.whiskerLeft_smul, Linear.smul_comp, Linear.comp_smul]

section
variable (w : G → G → G → kˣ) (hw : IsAssociatorCocycle w)
local notation "V" => GradedVec k G
local notation "T" => TwistedGradedVec w hw

/-- Regard F as a functor with domain Vec_G^w. -/
abbrev fromTwist : T ⥤ C := F

/-- The tensorator μ on a cocycle twist of the domain. -/
def tensoratorOnTwist (X Y : T) :
    (fromTwist F w hw).obj X ⊗ (fromTwist F w hw).obj Y ≅ (fromTwist F w hw).obj (X ⊗ Y) :=
  (μ.app X).app Y

/-- The unit comparison with its target written as the concrete degree-one diagram. -/
def unitOnDiagram : 𝟙_ C ≅ F.obj ⟨(diagramConvolution k G).tensorUnit, (finiteIsMonoidal k G).prop_unit⟩ := ε

/-- The unit map ε on a cocycle twist of the domain. -/
def unitOnTwist : 𝟙_ C ≅ (fromTwist F w hw).obj (𝟙_ T) := unitOnDiagram F ε

set_option backward.isDefEq.respectTransparency false in
/-- A tensor comparison is strong monoidal on Vec_G^w when it intertwines α^w, λ^w and ρ^w. -/
def coreOnTwist
    (ha : ∀ X Y Z : V, ((μ.app X).app Y).hom ▷ F.obj Z ≫ ((μ.app (X ⊗ Y)).app Z).hom ≫
      F.map (finiteTwistAssociator w X Y Z).hom = (α_ (F.obj X) (F.obj Y) (F.obj Z)).hom ≫
      F.obj X ◁ ((μ.app Y).app Z).hom ≫ ((μ.app X).app (Y ⊗ Z)).hom)
    (hl : ∀ X : V, (λ_ (F.obj X)).hom = ε.hom ▷ F.obj X ≫ ((μ.app (𝟙_ V)).app X).hom ≫ F.map (finiteTwistLeft w X).hom)
    (hr : ∀ X : V, (ρ_ (F.obj X)).hom = F.obj X ◁ ε.hom ≫ ((μ.app X).app (𝟙_ V)).hom ≫ F.map (finiteTwistRight w X).hom) :
    (fromTwist F w hw).CoreMonoidal where
  εIso := unitOnTwist F ε w hw
  μIso := tensoratorOnTwist F μ w hw
  μIso_hom_natural_left := fun f Z => congrArg (fun a => NatTrans.app a (show V from Z)) (μ.hom.naturality f)
  μIso_hom_natural_right := fun X f => (μ.hom.app (show V from X)).naturality f
  associativity := fun X Y Z => ha X Y Z
  left_unitality := hl
  right_unitality := hr

end

/-- The tensorator is μ on all objects. The unit comparison is sε, with s
determined by the transported right unitor at the tensor unit. -/
def reconstructedCoreMonoidal : (fromReconstructedTwist F ε μ).CoreMonoidal :=
  let s := (exists_unitorScalar F ε μ).choose
  let hs := (exists_unitorScalar F ε μ).choose_spec
  coreOnTwist F (scaleIsoByUnit s ε) μ _ (associatorScalar_isCocycle F ε μ)
    (corrected_assoc F ε μ) (fun X => corrected_left F ε μ s X (hs.1 X))
    (fun X => corrected_right F ε μ s X (hs.2 X))

end GradedVec
end CatLib
