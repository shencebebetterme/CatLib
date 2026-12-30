/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-17 22:21:44 +08:00
-/
module

public import CatLib.CategoryTheory.Linear.MonoidalEnvelope
public import CatLib.CategoryTheory.Linear.TensorLift
public import CatLib.FusionCategory.Deligne.Factors

/-! # Extending a bilinear tensor functor to the fusion Deligne product -/

@[expose] public section
noncomputable section
namespace CatLib.DeligneTensorProduct
open CategoryTheory MonoidalCategory Limits Functor
attribute [local instance] Abelian.hasFiniteBiproducts fusionProductCategory
set_option backward.isDefEq.respectTransparency false
universe u
variable {k : Type u} [Field k] [IsAlgClosed k] {C D E : Type (u+1)}
  [Category.{u} C] [Category.{u} D] [Category.{u} E]
  [FusionCategory k C] [FusionCategory k D] [FusionCategory k E]

/-- The right-exact Deligne lift is the extension of the action on pure pairs
to tensor products of arrows and finite sums. -/
def matrixLiftIso (H : RightExactBilinearFunctor k C D E) :
    Mat_.lift H.isBilinear.lift ≅ ((ofFusion k C D).lift H).obj := by
  let (X : FusionProduct k C D) : Projective X := FusionCategory.projective k X
  let T := ofFusion k C D
  let V := Mat_.lift H.isBilinear.lift
  let W : RightExactLinearFunctor k (FusionProduct k C D) E :=
    ⟨V, (exact_of_all_projective V).2, inferInstanceAs (V.Linear k)⟩
  have h : T.tensor.obj ⋙ V ≅ H.obj :=
    isoWhiskerRight (ofFusionExteriorIso k C D) V ≪≫
      isoWhiskerLeft (LinearTensorProduct.exterior k C D)
        (Mat_.embeddingLiftIso H.isBilinear.lift) ≪≫ H.isBilinear.exteriorIso
  exact (rightExactLinear k (FusionProduct k C D) E).ι.mapIso
    (T.isoLift H W (ObjectProperty.isoMk _ h))

/-- Transport the strong tensor structure of the matrix extension to the Deligne lift. -/
@[instance_reducible] def monoidalLift (H : RightExactBilinearFunctor k C D E)
    [H.obj.Monoidal] : ((ofFusion k C D).lift H).obj.Monoidal := by
  let := AdditiveEnvelope.liftMonoidal H.isBilinear.lift
  exact Functor.Monoidal.transport (matrixLiftIso H)

end CatLib.DeligneTensorProduct
