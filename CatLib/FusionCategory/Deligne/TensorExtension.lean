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

/-- Extend on pure tensors, then take finite direct sums. The abelian
universal property transports this structure to the chosen Deligne lift. -/
@[instance_reducible] def monoidalLift (H : RightExactBilinearFunctor k C D E)
    [H.obj.Monoidal] : ((ofFusion k C D).lift H).obj.Monoidal := by
  let (Y : D) : (Prod.sectL C Y ⋙ H.obj).Additive :=
    rightExactFunctor_le_additiveFunctor _ _ _ (H.property.1 Y).1
  let (Y : D) : (Prod.sectL C Y ⋙ H.obj).Linear k := (H.property.1 Y).2
  let (X : C) : (Prod.sectR X D ⋙ H.obj).Additive :=
    rightExactFunctor_le_additiveFunctor _ _ _ (H.property.2 X).1
  let (X : C) : (Prod.sectR X D ⋙ H.obj).Linear k := (H.property.2 X).2
  let (X : FusionProduct k C D) : Projective X := FusionCategory.projective k X
  let T := ofFusion k C D
  let U := LinearTensorProduct.lift k H.obj
  letI := AdditiveEnvelope.sumMonoidal E
  let V := U.mapMat_ ⋙ Mat_.lift (𝟭 E)
  let V' : RightExactLinearFunctor k (FusionProduct k C D) E :=
    ⟨V, (exact_of_all_projective V).2, inferInstanceAs (V.Linear k)⟩
  have h : T.tensor.obj ⋙ V ≅ H.obj :=
    isoWhiskerRight (ofFusionExteriorIso k C D) V ≪≫
      isoWhiskerLeft (LinearTensorProduct.exterior k C D ⋙ U) (Mat_.embeddingLiftIso (𝟭 E)) ≪≫
      LinearTensorProduct.exteriorLiftIso k H.obj
  let i : V'.obj ≅ (T.lift H).obj := (rightExactLinear k (FusionProduct k C D) E).ι.mapIso
    (T.isoLift H V' (ObjectProperty.isoMk _ h))
  letI : V'.obj.Monoidal := inferInstanceAs V.Monoidal
  exact Functor.Monoidal.transport i

end CatLib.DeligneTensorProduct
