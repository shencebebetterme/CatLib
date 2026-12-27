/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-27 14:59:37 +08:00
-/
import CatLib.FusionCategory.Morita.PicardConstraints
import CatLib.FusionCategory.Morita.PicardTensor
import CatLib.FusionCategory.Grading.PicardSectorTwist
import CatLib.FusionCategory.Grading.PicardSectorObstruction
import CatLib.FusionCategory.Grading.CircleObstruction
import CatLib.FusionCategory.Morita.PicardTwist

/-! Check the two outer module structures against the balancing in
the convention where the lineators go out of the pairing. -/

open CategoryTheory MonoidalCategory CatLib CatLib.PicardModule
universe u z
attribute [local instance] Abelian.hasFiniteBiproducts
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 1200000
variable {k : Type u} [Field k] [IsAlgClosed k] [CharZero k]
    {C : Type (max z u)} [Category.{u} C] [BraidedFusionCategory k C]
    (nd : IsMugerNondegenerate C) (M N : PicardModule k C)

example (m : M.fusionBimodule.carrier) (X : C) (n : N.fusionBimodule.carrier) :
    let V := relativeProduct.{u,z} nd M N
    (V.outer.rightIso m n X).inv =
      (V.tensor.obj.balance m X n).inv ≫ (V.outer.leftIso X m n).inv := by
  let V := relativeProduct.{u,z} nd M N
  have h : V.outer.rightIso m n X = V.outer.leftIso X m n ≪≫ V.tensor.obj.balance m X n :=
    Iso.ext (relativeProduct_isModuleProduct.{u,z} nd m X n)
  exact congrArg Iso.inv h

example {G : Type*} [Group G] (F : Discrete G ⥤ PicardModule k C)
    [@Functor.Monoidal _ _ _ _ _ (PicardModule.monoidal k C nd) F] (a b : G) :
    IsModuleProduct.{u,z} (sectorTensor.{u,z} nd F a b) :=
  sectorTensor_isModuleProduct.{u,z} nd F a b

open scoped MonoidalLeftAction

example {G : Type*} [Group G] (D : Discrete G ⥤ BraidedAut k C) [D.Monoidal] :
    letI := PicardModule.monoidal k C nd
    ∃ (F : Discrete G ⥤ PicardModule k C) (_ : F.Monoidal),
      ∀ (g : G) (X : C) (m : (F.obj (Discrete.mk g)).fusionBimodule.carrier),
        Nonempty (X ⊙ₗ m ≅ ((BraidedAut.action D).obj (Discrete.mk g)).obj X ⊙ₗ m) := by
  let := PicardModule.monoidal k C nd
  let := PicardModule.boundaryMonoidal k C nd
  let E := boundaryEquivalence k C nd
  let := E.inverseMonoidal
  let F := D ⋙ E.inverse
  have h : MonoidallyIsomorphic (F ⋙ E.functor) D :=
    (MonoidallyIsomorphic.assoc D E.inverse E.functor).trans
      (((MonoidallyIsomorphic.counit E).whiskerLeft D).trans (MonoidallyIsomorphic.rightUnitor D))
  obtain ⟨t,_,_⟩ := exists_sectorTwist.{u,z} nd F D h
  exact ⟨F,inferInstance,fun g X m => ⟨((F.obj (Discrete.mk g)).boundaryCrossing (t g) X m).symm⟩⟩
