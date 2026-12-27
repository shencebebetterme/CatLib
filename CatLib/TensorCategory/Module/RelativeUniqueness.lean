/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-27 18:23:44 +08:00
-/
module

public import CatLib.TensorCategory.Module.RelativeCentralComparison

/-! # Uniqueness of central relative Deligne products

The equivalence given by the balanced universal property is strong
monoidal and preserves the specified outer central functor. The acting
category may itself be a product, so one comparison handles both outer
actions and their interchange.
-/

@[expose] public section
noncomputable section
namespace CatLib.RelativeDeligneTensorProduct
open CategoryTheory Category Limits MonoidalCategory BalancedBifunctor
open scoped CategoryTheory.Prod
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1500000
universe u v
variable {k : Type*} [Field k] {D M N : Type*} {P Q : Type u}
    [Category* D] [Category* M] [Category* N] [Category.{v} P] [Category.{v} Q]
    [Abelian M] [Abelian N] [Abelian P] [Abelian Q]
    [Linear k M] [Linear k N] [Linear k P] [Linear k Q]
    [MonoidalCategory D] [MonoidalCategory M] [MonoidalCategory N]
    [MonoidalCategory P] [MonoidalPreadditive P] [MonoidalLinear k P]
    [∀ X : P, PreservesFiniteColimits (tensorLeft X)]
    [∀ X : P, PreservesFiniteColimits (tensorRight X)]
    [MonoidalCategory Q] [MonoidalPreadditive Q] [MonoidalLinear k Q]
    [∀ X : Q, PreservesFiniteColimits (tensorLeft X)]
    [∀ X : Q, PreservesFiniteColimits (tensorRight X)]
    (R : D ⥤ Center M) (L : D ⥤ Center N) [R.Monoidal] [L.Monoidal]
    {J : Type*} [Category* J] [MonoidalCategory J]

/-- The comparison realizes an equivalence of the two monoidal products
over any fixed outer action, with the prescribed balanced isomorphism. -/
theorem compare_over :
    letI := RestrictAction.right (R ⋙ Center.forget M) M
    letI := RestrictAction.action (L ⋙ Center.forget N) N
    ∀ (T : RelativeDeligneTensorProduct.{v,u} (C := D) (M := M) (N := N) (P := P) k)
      (S : RelativeDeligneTensorProduct.{v,u} (C := D) (M := M) (N := N) (P := Q) k)
      [T.tensor.obj.toFunctor.Monoidal] [S.tensor.obj.toFunctor.Monoidal],
      TensorCompatible R L T.tensor.obj → TensorCompatible R L S.tensor.obj →
      ∀ (W : J ⥤ M × N) [W.Monoidal] (σ : ∀ t x, W.obj t ⊗ x ⟶ x ⊗ W.obj t)
        (A : J ⥤ Center P) (B : J ⥤ Center Q) [A.Monoidal] [B.Monoidal]
        (a : W ⋙ T.tensor.obj.toFunctor ≅ A ⋙ Center.forget P)
        (b : W ⋙ S.tensor.obj.toFunctor ≅ B ⋙ Center.forget Q)
        [a.hom.IsMonoidal] [b.hom.IsMonoidal],
        (∀ t x, FusionCenter.Crosses T.tensor.obj.toFunctor (σ t x) (A.obj t) (a.hom.app t)) →
        (∀ t x, FusionCenter.Crosses S.tensor.obj.toFunctor (σ t x) (B.obj t) (b.hom.app t)) →
        ∃ _ : (T.comparison S).functor.Monoidal,
          MonoidallyIsomorphic B (A ⋙ FusionCenter.mapEquivalence (T.comparison S).functor) := by
  let := RestrictAction.right (R ⋙ Center.forget M) M
  let := RestrictAction.action (L ⋙ Center.forget N) N
  intro T S _ _ hu hv W _ σ A B _ _ a b _ _ ha hb
  obtain ⟨mon,hi⟩ := exists_monoidal_of_balanced R L T (T.comparison S).functor
    S.tensor.obj (T.comparisonTensorIso S) hu hv
  let i : T.tensor.obj.toFunctor ⋙ (T.comparison S).functor ≅ S.tensor.obj.toFunctor :=
    forget.mapIso (T.comparisonTensorIso S)
  have : i.hom.IsMonoidal := hi
  exact ⟨mon,T.compare_over_of_monoidal (T.comparison S).functor
    S.tensor.obj.toFunctor i W σ A B a b ha hb⟩

end CatLib.RelativeDeligneTensorProduct
