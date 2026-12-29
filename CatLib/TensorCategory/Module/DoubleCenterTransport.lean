/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-29 11:49:37 +08:00
-/
module

public import CatLib.TensorCategory.Module.ExactCenter
public import CatLib.CategoryTheory.Monoidal.CenterComparison

/-! # Double central translation

The composite of the two central actions is the center functor of the
double centralizer equivalence. This lifts the relative comparison of
`DualCenterComparison` to the centers themselves.

See EGNO, *Tensor Categories*, §7.16, and
Kong–Zheng, *The center functor is fully faithful*, §3 (R965).
-/

@[expose] public section
noncomputable section
namespace CatLib.DualModuleCategory
open CategoryTheory Category MonoidalCategory MonoidalLeftAction MonoidalOpposite Limits
open Functor.LaxLeftLinear Functor.LaxMonoidal FusionCenter
open scoped MonoidalLeftAction
set_option maxHeartbeats 1200000
set_option maxRecDepth 4600
set_option synthInstance.maxSize 4096
set_option backward.isDefEq.respectTransparency false
variable (k : Type*) [Field k] (C M : Type*) [Category* C] [MonoidalCategory C] [RigidCategory C]
    [Category* M] [Abelian M] [Linear k M] [MonoidalLeftAction C M]
    [∀ X : C, (actionLeft M X).Linear k]
local notation "D" => DualModuleCategory C M k
local notation "J" => centerAction C M k
local notation "L" => centerAction (D) M k
local notation "K" => doubleDualAction k C M
local instance doubleTranslationRex (X : C) : PreservesFiniteColimits (actionLeft M X) := (actionLeft_exact X).2

/-- The tensor equivalence with the double dual induces the iterated
central action. -/
theorem doubleCenter_transport [(K).IsEquivalence] :
    MonoidallyIsomorphic ((J) ⋙ (L)) (mapEquivalence (K)) := by
  let i : ((J) ⋙ (L)) ⋙ Center.forget _ ≅ ((𝟭 (Center C)) ⋙ Center.forget _) ⋙ (K) :=
    NatIso.ofComponents (doubleCenterCarrierIso k C M) (by
      intro Z W f
      exact congrArg RelativeCenter.Hom.f ((doubleCenterComparisonIso k C M).hom.naturality f))
  refine (compareOver (K) (𝟭 (Center C)) ((J) ⋙ (L)) i ?_ ?_).trans
    ⟨(mapEquivalence (K)).leftUnitor, inferInstanceAs (mapEquivalence (K)).leftUnitor.hom.IsMonoidal⟩
  · intro Z W
    rw [MonoidalCategory.tensorHom_def]
    apply Quiver.Hom.unmop_inj
    apply ObjectProperty.hom_ext
    apply ModuleFunctor.Hom.ext
    ext m
    change (𝟙 _ ≫ (αₗ Z.1 W.1 m).inv) ≫ 𝟙 _ =
      (𝟙 _ ≫ Z.1 ⊴ₗ 𝟙 _) ≫ (αₗ Z.1 W.1 m).inv ≫ 𝟙 _ ⊵ₗ m
    simp
  intro Z X
  apply Quiver.Hom.unmop_inj
  apply ObjectProperty.hom_ext
  apply ModuleFunctor.Hom.ext
  ext m
  change 𝟙 _ ≫ (αₗ Z.1 X m).inv ≫ (Z.2.β X).hom ⊵ₗ m =
    (centralActionIso Z X m).hom ≫ X ⊴ₗ 𝟙 _ ≫ (αₗ X Z.1 m).inv
  simp [centralActionIso]

end CatLib.DualModuleCategory
