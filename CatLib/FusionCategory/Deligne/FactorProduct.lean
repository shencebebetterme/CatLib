/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-18 12:41:30 +08:00
-/
module

public import CatLib.FusionCategory.Deligne.ExactFactorization
public import CatLib.CategoryTheory.Abelian.DeligneSquare
public import CatLib.TensorCategory.Center.FactorizationOrder

/-! # The underlying linear Deligne product of an exact factorization -/

@[expose] public section
noncomputable section
open CategoryTheory MonoidalCategory Limits
namespace CatLib.ClosedSimpleClasses.ExactFactorization
open DeligneTensorProduct
attribute [local instance] Abelian.hasFiniteBiproducts fusionCategory fusionProductCategory
set_option backward.isDefEq.respectTransparency false
universe u
variable {k : Type u} [Field k] [IsAlgClosed k] {C : Type (u+1)} [CategoryTheory.Category.{u} C]
    [FusionCategory k C] [Fintype (SimpleClass C)] {S T : ClosedSimpleClasses k C}

omit [Fintype (SimpleClass C)] in
/-- Multiplication in a prescribed order, without a braiding. -/
def ordered (S T : ClosedSimpleClasses k C) : RightExactBilinearFunctor k S.Category T.Category C := by
  let (X : S.Category) : Projective X := FusionCategory.projective k X
  let (Y : T.Category) : Projective Y := FusionCategory.projective k Y
  let H := S.property.ι.prod T.property.ι ⋙ tensor C
  refine ⟨H, ?_, ?_⟩
  · intro Y
    let L := Prod.sectL S.Category Y ⋙ H
    let : L.Additive := ⟨by
      intro X Z f g
      change (f.hom + g.hom) ⊗ₘ 𝟙 Y.obj = f.hom ⊗ₘ 𝟙 Y.obj + g.hom ⊗ₘ 𝟙 Y.obj
      simp⟩
    let : L.Linear k := ⟨by
      intro X Z f a
      change (a • f.hom) ⊗ₘ 𝟙 Y.obj = a • (f.hom ⊗ₘ 𝟙 Y.obj)
      simp⟩
    exact ⟨(exact_of_all_projective L).2, inferInstanceAs (L.Linear k)⟩
  · intro X
    let R := Prod.sectR X T.Category ⋙ H
    let : R.Additive := ⟨by
      intro Y Z f g
      change 𝟙 X.obj ⊗ₘ (f.hom + g.hom) = 𝟙 X.obj ⊗ₘ f.hom + 𝟙 X.obj ⊗ₘ g.hom
      simp⟩
    let : R.Linear k := ⟨by
      intro Y Z f a
      change 𝟙 X.obj ⊗ₘ (a • f.hom) = a • (𝟙 X.obj ⊗ₘ f.hom)
      simp⟩
    exact ⟨(exact_of_all_projective R).2, inferInstanceAs (R.Linear k)⟩

variable (h : S.ExactFactorization T)

include h in
theorem ordered_equivalence (P : DeligneTensorProduct.{u,u+1} k S.Category T.Category
    (FusionProduct k S.Category T.Category)) : (P.lift (ordered S T)).obj.IsEquivalence := by
  let a := DeligneTensorProduct.labelEquiv k S.Category
  let b := DeligneTensorProduct.labelEquiv k T.Category
  let e := ((a.trans S.simpleEquiv).prodCongr (b.trans T.simpleEquiv)).trans h.labelEquiv
  refine P.isEquivalence_lift_of_simplePairs (ordered S T) a b
    (split_of_isAlgClosed _ k) (split_of_isAlgClosed _ k) (split_of_isAlgClosed C k)
    (IsMultifusionCategory.semisimple (k := k)) (IsMultifusionCategory.semisimple (k := k))
    (IsMultifusionCategory.semisimple (k := k)) e ?_
  intro i j
  exact (tensorIso (S.underlyingRepIso (a i)) (T.underlyingRepIso (b j))).symm ≪≫
    (h.repIso (S.simpleEquiv (a i), T.simpleEquiv (b j))).symm

include h in
/-- The abelian product T ⊠ S with exterior pairing (Y,X) ↦ X ⊗ Y. -/
def product : DeligneTensorProduct.{u,u+1} k T.Category S.Category C := by
  let P := ofFusion k S.Category T.Category
  let H := ordered S T
  let := h.ordered_equivalence P
  let e := (P.lift H).obj.asEquivalence
  let : e.functor.Linear k := (P.lift H).property.2
  let a : S.Category ≌ S.Category := CategoryTheory.Equivalence.refl
  let b : T.Category ≌ T.Category := CategoryTheory.Equivalence.refl
  let : a.functor.Linear k := inferInstanceAs ((𝟭 S.Category).Linear k)
  let : b.functor.Linear k := inferInstanceAs ((𝟭 T.Category).Linear k)
  exact (P.ofSquare a b e H (P.liftIso H).symm).swap

end CatLib.ClosedSimpleClasses.ExactFactorization
