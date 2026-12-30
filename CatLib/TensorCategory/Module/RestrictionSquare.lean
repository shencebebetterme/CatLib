/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-19 21:16:43 +08:00
-/
module

public import CatLib.TensorCategory.Module.ActionLineator

/-! # Restricting a module functor around a monoidal square -/

@[expose] public section
noncomputable section
namespace CatLib.RestrictAction
open CategoryTheory Limits MonoidalCategory MonoidalLeftAction
open scoped MonoidalLeftAction Classical
open Functor.LaxLeftLinear Functor.LeftLinear
set_option maxRecDepth 4600
set_option maxHeartbeats 1100000
set_option synthInstance.maxSize 4096
universe l u v w
attribute [local instance] endofunctorMonoidalCategory
set_option backward.isDefEq.respectTransparency false
open Functor.LaxMonoidal Functor.OplaxMonoidal
variable {A B C D : Type*} [Category* A] [Category* B] [Category* C] [Category* D]
    [MonoidalCategory A] [MonoidalCategory B] [MonoidalCategory C] [MonoidalCategory D]
    (i : A ⥤ B) [i.Monoidal] (F : B ⥤ D) [F.Monoidal]
    (j : A ⥤ C) [j.Monoidal] (G : C ⥤ D) [G.Monoidal]
    (z : j ⋙ G ≅ i ⋙ F) [z.hom.IsMonoidal]

variable {N : Type*} [Category* N] [MonoidalLeftAction D N]

theorem nested_assoc (X Y : A) (n : N) :
    letI := action F N
    letI := action i N
    (αₗ X Y n).hom = δ (i ⋙ F) X Y ⊵ₗ n ≫ (αₗ (F.obj (i.obj X)) (F.obj (i.obj Y)) n).hom := by
  let := action F N
  let := action i N
  change F.map (δ i X Y) ⊵ₗ n ≫ δ F (i.obj X) (i.obj Y) ⊵ₗ n ≫ _ = _
  rw [← comp_actionHomLeft_assoc]
  rfl

theorem nested_unit (n : N) :
    letI := action F N
    letI := action i N
    (λₗ[A] n).hom = η (i ⋙ F) ⊵ₗ n ≫ (λₗ[D] n).hom := by
  let := action F N
  let := action i N
  change F.map (η i) ⊵ₗ n ≫ η F ⊵ₗ n ≫ _ = _
  rw [← comp_actionHomLeft_assoc]
  rfl

theorem tensor_act {X X' Y Y' : D} (f : X ⟶ X') (g : Y ⟶ Y') (n : N) :
    (f ⊗ₘ g) ⊵ₗ n ≫ (αₗ X' Y' n).hom =
      (αₗ X Y n).hom ≫ X ⊴ₗ g ⊵ₗ n ≫ f ⊵ₗ (Y' ⊙ₗ n) := by
  have e := actionAssocIso_hom_naturality f g (𝟙 n)
  rw [actionHom_id,actionHom_id,actionHom_def'] at e
  exact e

theorem square_assoc (X Y : A) (n : N) :
    z.hom.app (X ⊗ Y) ⊵ₗ n ≫ δ (i ⋙ F) X Y ⊵ₗ n ≫
      (αₗ (F.obj (i.obj X)) (F.obj (i.obj Y)) n).hom =
    (δ (j ⋙ G) X Y ⊵ₗ n ≫ (αₗ (G.obj (j.obj X)) (G.obj (j.obj Y)) n).hom) ≫
      G.obj (j.obj X) ⊴ₗ z.hom.app Y ⊵ₗ n ≫
        z.hom.app X ⊵ₗ (F.obj (i.obj Y) ⊙ₗ n) := by
  rw [← comp_actionHomLeft_assoc,NatTrans.IsMonoidal.app_tensor_comp_δ,comp_actionHomLeft,Category.assoc]
  erw [tensor_act,Category.assoc]
  rfl

variable {M : Type*} [Category* M] [MonoidalLeftAction A M]

@[instance_reducible] def square (J : M ⥤ N)
    (h : letI := action F N; letI := action i N; J.LeftLinear A) :
    letI := action G N
    letI := action j N
    J.LeftLinear A := by
  let U := curriedActionMop D N
  let e := Functor.isoWhiskerRight z U
  have t : NatTrans.IsMonoidal (show j ⋙ G ⋙ U ⟶ i ⋙ F ⋙ U from e.hom) := by
    have eq : (show j ⋙ G ⋙ U ⟶ i ⋙ F ⋙ U from e.hom) =
        (Functor.associator j G U).inv ≫ Functor.whiskerRight z.hom U ≫
          (Functor.associator i F U).hom := by
      ext X
      simp [e]
    rw [eq]
    infer_instance
  let s := (letI := action F N; action i N)
  let r := (letI := action G N; action j N)
  let K := @IdentityLineator.ofMonoidal A N _ _ _ s r e t
  let L := @ModuleFunctor.mk A _ _ M N _ _ _ s J h
  let R := @ModuleFunctor.mk A _ _ N N _ _ s r (𝟭 N) K
  exact @ModuleFunctor.linear A _ _ M N _ _ _ r (@ModuleFunctor.comp A _ _ M N _ _ _ s N _ r L R)

end CatLib.RestrictAction
