/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-19 15:44:06 +08:00
-/
module

public import CatLib.TensorCategory.Deequivariantization.Modularization
public import CatLib.TensorCategory.Deequivariantization.DescentMonoidal
public import CatLib.TensorCategory.Condensation.AlgebraIso

/-! # Braided scalar twists over a transparent commutative algebra -/

@[expose] public section
noncomputable section
namespace CatLib.GaloisAlgebra
open CategoryTheory Limits MonoidalCategory Category BraidedCategory
open scoped Classical
attribute [local instance] Abelian.hasFiniteBiproducts
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 1100000
set_option maxRecDepth 4000
set_option backward.isDefEq.respectTransparency false

open CategoricalGroupAction Functor.LaxMonoidal
variable {C G : Type*} [Group G] [Category* C] [MonoidalCategory C] [BraidedCategory C]
    [HasCoequalizers C] [∀ X : C, PreservesColimitsOfSize.{0,0} (tensorLeft X)]
    [∀ X : C, PreservesColimitsOfSize.{0,0} (tensorRight X)]
    (A : Mon C) [IsCommMonObj A.X] (ρ : G →* End A)
    (tr : ∀ X, Centralizes X A.X)

local instance commCentral : CentralMonObj A.X := RightModules.braidedCentralMonObj A
local instance centralAction : IsCentralAction A ρ :=
  ⟨fun g X => braiding_naturality_left (actHom A ρ g) X⟩
local notation "D" => RightModules A.X

@[reassoc] theorem quotient_twist_braided (g : G) (M N : D) :
    RightModules.tensorQuotient ((twist A ρ g).obj M) ((twist A ρ g).obj N) ≫
      (twistTensorIso A ρ g M N).hom.f = RightModules.tensorQuotient M N :=
  quotient_twistTensorIso A ρ g M N

theorem braided_twists :
    letI := RightModules.braidedOfTransparent A.X tr
    letI := action A ρ
    letI : MonoidalGroupAction G D := monoidalAction A ρ
    IsBraidedGroupAction G D := by
  let := RightModules.braidedOfTransparent A.X tr
  let := action A ρ
  let : MonoidalGroupAction G D := monoidalAction A ρ
  constructor
  intro g M N
  let T := twist A ρ g
  apply Monad.Algebra.Hom.ext
  apply (cancel_epi (RightModules.tensorQuotient (T.obj M) (T.obj N))).mp
  change _ ≫ (twistTensorIso A ρ g M N).hom.f ≫ (β_ M N).hom.f =
    _ ≫ (β_ (T.obj M) (T.obj N)).hom.f ≫ (twistTensorIso A ρ g N M).hom.f
  rw [quotient_twist_braided_assoc,RightModules.quotient_braiding_of_transparent,
    RightModules.quotient_braiding_of_transparent_assoc,quotient_twist_braided]
  rfl

@[instance_reducible] def comparisonBraided :
    letI := RightModules.braidedOfTransparent A.X tr
    letI := action A ρ
    letI : MonoidalGroupAction G D := monoidalAction A ρ
    letI := braided_twists A ρ tr
    (comparison A ρ).Braided := by
  let := RightModules.braidedOfTransparent A.X tr
  let := action A ρ
  let : MonoidalGroupAction G D := monoidalAction A ρ
  let := braided_twists A ρ tr
  let : (comparison A ρ).Monoidal := comparisonMonoidal A ρ
  let := RightModules.freeBraidedOfTransparent A.X tr
  refine { toMonoidal := inferInstance, braided := ?_ }
  intro X Y
  apply EquivariantObject.Hom.ext
  exact Functor.LaxBraided.braided (F := (rightModuleMonad A.X).free) X Y

end CatLib.GaloisAlgebra
