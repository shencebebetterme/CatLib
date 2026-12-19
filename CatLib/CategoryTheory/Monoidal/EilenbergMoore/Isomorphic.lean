/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-19 15:02:59 +08:00
-/
module

public import CatLib.CategoryTheory.Monoidal.EilenbergMoore.Transport
public import CatLib.CategoryTheory.Monoidal.EilenbergMoore.Free

/-! # Changing a monoidal monad by an isomorphism -/

@[expose] public section
noncomputable section
namespace CatLib.MonoidalEM
open CategoryTheory Category MonoidalCategory Functor.LaxMonoidal
variable {C : Type*} [Category* C] [MonoidalCategory C]
set_option maxHeartbeats 500000
variable {S T : Monad C} [IsMonoidalMonad S] [IsMonoidalMonad T] (e : S ≅ T)
  [(MonadIso.toNatIso e).hom.IsMonoidal]
local notation "J" => Monad.algebraFunctorOfMonadHom e.hom
set_option backward.isDefEq.respectTransparency false

omit [(MonadIso.toNatIso e).hom.IsMonoidal] [MonoidalCategory C]
    [IsMonoidalMonad S] [IsMonoidalMonad T] in
theorem component_iso (X : C) : IsIso (e.hom.app X) :=
  ((MonadIso.toNatIso e).app X).isIso_hom

attribute [local instance] component_iso

@[reassoc] theorem tensor_change (X Y : C) :
    μ S.toFunctor X Y ≫ e.hom.app (X ⊗ Y) =
      (e.hom.app X ⊗ₘ e.hom.app Y) ≫ μ T.toFunctor X Y :=
  NatTrans.IsMonoidal.tensor (τ := (MonadIso.toNatIso e).hom) _ _

include e in
theorem change_strength [InvertibleStrength T] : InvertibleStrength S where
  left X Y := by
    have : IsIso (((S.η.app X ▷ S.obj Y) ≫ μ S.toFunctor X Y) ≫ e.hom.app (X ⊗ Y)) := by
      have := InvertibleStrength.left (T := T) X Y
      rw [assoc,tensor_change,whiskerRight_comp_tensorHom_assoc,e.hom.app_η,tensorHom_def',assoc]
      infer_instance
    exact IsIso.of_isIso_comp_right _ (e.hom.app (X ⊗ Y))
  right X Y := by
    have : IsIso (((S.obj X ◁ S.η.app Y) ≫ μ S.toFunctor X Y) ≫ e.hom.app (X ⊗ Y)) := by
      have := InvertibleStrength.right (T := T) X Y
      rw [assoc,tensor_change,whiskerLeft_comp_tensorHom_assoc,e.hom.app_η,
        MonoidalCategory.tensorHom_def,assoc]
      infer_instance
    exact IsIso.of_isIso_comp_right _ (e.hom.app (X ⊗ Y))

theorem restrict_bilin {A B D : T.Algebra} {f : A.A ⊗ B.A ⟶ D.A} (h : Bilin A B D f) :
    Bilin ((J).obj A) ((J).obj B) ((J).obj D) f := by
  change ((e.hom.app _ ≫ A.a) ⊗ₘ (e.hom.app _ ≫ B.a)) ≫ f =
    μ S.toFunctor A.A B.A ≫ S.map f ≫ e.hom.app _ ≫ D.a
  rw [← tensorHom_comp_tensorHom,assoc,h,e.hom.naturality_assoc,tensor_change_assoc]

variable [Limits.HasReflexiveCoequalizers C]
    [Monad.PreservesColimitOfIsReflexivePair S.toFunctor]
    [Monad.PreservesColimitOfIsReflexivePair T.toFunctor]
    [Polyad.TensorExact C] [InvertibleStrength S] [InvertibleStrength T]
attribute [local instance] monoidal forget

omit [Polyad.TensorExact C] [InvertibleStrength S] [InvertibleStrength T]
  [Monad.PreservesColimitOfIsReflexivePair T.toFunctor] in
theorem reverse_bilin (A B : T.Algebra) :
    Bilin A B ((Monad.algebraFunctorOfMonadHom e.inv).obj (prod ((J).obj A) ((J).obj B)))
      (q ((J).obj A) ((J).obj B)) := by
  let P := prod ((J).obj A) ((J).obj B)
  let f := q ((J).obj A) ((J).obj B)
  change (A.a ⊗ₘ B.a) ≫ f = μ T.toFunctor A.A B.A ≫ T.map f ≫ e.inv.app P.A ≫ P.a
  have h := universal ((J).obj A) ((J).obj B)
  change ((e.hom.app _ ≫ A.a) ⊗ₘ (e.hom.app _ ≫ B.a)) ≫ f =
    μ S.toFunctor A.A B.A ≫ S.map f ≫ P.a at h
  apply (cancel_epi (e.hom.app A.A ⊗ₘ e.hom.app B.A)).mp
  rw [tensorHom_comp_tensorHom_assoc,h,← tensor_change_assoc,← e.hom.naturality_assoc]
  have z : e.hom.app P.A ≫ e.inv.app P.A = 𝟙 _ := (MonadIso.toNatIso e).hom_inv_id_app P.A
  erw [← assoc (e.hom.app P.A),z,id_comp]


def changeUnit : S.free.obj (𝟙_ C) ⟶ (J).obj (T.free.obj (𝟙_ C)) where
  f := e.hom.app _
  h := by
    change S.map _ ≫ e.hom.app _ ≫ T.μ.app _ = S.μ.app _ ≫ _
    rw [e.hom.app_μ,assoc]

def changeTensor (A B : T.Algebra) :
    prod ((J).obj A) ((J).obj B) ⟶ (J).obj (prod A B) :=
  desc (restrict_bilin e (universal A B))

omit [Polyad.TensorExact C] [InvertibleStrength S] [InvertibleStrength T] in
@[reassoc] theorem change_fac (A B : T.Algebra) :
    q ((J).obj A) ((J).obj B) ≫ (changeTensor e A B).f = q A B :=
  fac (restrict_bilin e (universal A B))

omit [Polyad.TensorExact C] in
theorem change_iso (A B : T.Algebra) : IsIso (changeTensor e A B) := by
  refine @Monad.algebra_iso_of_iso _ _ S _ _ (changeTensor e A B) ?_
  let u := desc (reverse_bilin e A B)
  have hu : q A B ≫ u.f = q ((J).obj A) ((J).obj B) := fac (reverse_bilin e A B)
  refine ⟨u.f,?_,?_⟩
  · apply (cancel_epi (q ((J).obj A) ((J).obj B))).mp
    erw [change_fac_assoc,hu,comp_id]
  · apply (cancel_epi (q A B)).mp
    erw [← assoc,hu,change_fac,comp_id]

@[instance_reducible] def changeMonoidal : (J).Monoidal := by
  let : ((J) ⋙ S.forget).LaxMonoidal := (inferInstance : T.forget.LaxMonoidal)
  let : (J).LaxMonoidal := laxMonoidalOfComposite (J) S.forget (changeUnit e) (changeTensor e)
    (e.hom.app_η _) (change_fac e)
  let : IsIso (ε (J)) := by
    refine @Monad.algebra_iso_of_iso _ _ S _ _ (changeUnit e) ?_
    exact component_iso e _
  let : ∀ A B, IsIso (μ (J) A B) := change_iso e
  exact Functor.Monoidal.ofLaxMonoidal (J)

end CatLib.MonoidalEM
