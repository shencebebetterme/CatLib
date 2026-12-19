/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-19 11:37:34 +08:00
-/
module

public import CatLib.FusionCategory.Deligne.ExactFactorization

/-! # Realizing an exact factorization with prescribed tensor models -/

@[expose] public section
noncomputable section
namespace CatLib.ClosedSimpleClasses.ExactFactorization
open CategoryTheory MonoidalCategory Limits DeligneTensorProduct
open scoped Classical
attribute [local instance] Abelian.hasFiniteBiproducts ClosedSimpleClasses.fusionCategory fusionProductCategory
set_option maxHeartbeats 1500000
set_option synthInstance.maxSize 4096
universe u
variable {k : Type u} [Field k] [IsAlgClosed k]
    {A B C : Type (u+1)} [CategoryTheory.Category.{u} A] [CategoryTheory.Category.{u} B]
    [CategoryTheory.Category.{u} C] [BraidedFusionCategory k A] [BraidedFusionCategory k B]
    [BraidedFusionCategory k C] [Fintype (SimpleClass C)]
    {S T : ClosedSimpleClasses k C}
set_option backward.isDefEq.respectTransparency false

/-- Replace either factor by any linearly tensor equivalent model.
The equivalences of factors need not preserve braidings. -/
theorem withModels (h : S.ExactFactorization T)
    (f : S.Category ≌ A) (g : T.Category ≌ B)
    [f.functor.Linear k] [g.functor.Linear k] [f.functor.Monoidal] [g.functor.Monoidal] :
    ∃ E : FusionProduct k A B ≌ C, E.functor.Linear k ∧ Nonempty E.functor.Monoidal ∧
      Nonempty ((ofFusion k A B).tensor.obj ⋙ E.functor ≅
        (f.inverse ⋙ S.property.ι).prod (g.inverse ⋙ T.property.ι) ⋙ tensor C) := by
  let : f.inverse.Monoidal := f.inverseMonoidal
  let : g.inverse.Monoidal := g.inverseMonoidal
  let : f.inverse.Linear k := CategoryTheory.Equivalence.inverseLinear k f
  let : g.inverse.Linear k := CategoryTheory.Equivalence.inverseLinear k g
  let : f.inverse.Additive := Functor.additive_of_preserves_binary_products _
  let : g.inverse.Additive := Functor.additive_of_preserves_binary_products _
  let F := f.inverse ⋙ S.property.ι
  let G := g.inverse ⋙ T.property.ι
  let H := FusionImage.pairBilinear k F G
  let : H.obj.Monoidal := (inferInstance : (F.prod G ⋙ tensor C).Monoidal)
  let a := DeligneTensorProduct.labelEquiv k A
  let b := DeligneTensorProduct.labelEquiv k B
  let x := a.trans (SimpleClass.equivOfEquivalence f.symm)
  let y := b.trans (SimpleClass.equivOfEquivalence g.symm)
  let e := ((x.trans S.simpleEquiv).prodCongr (y.trans T.simpleEquiv)).trans h.labelEquiv
  let P := ofFusion k A B
  have eq : (P.lift H).obj.IsEquivalence := by
    refine P.isEquivalence_lift_of_simplePairs H a b
      (split_of_isAlgClosed _ k) (split_of_isAlgClosed _ k) (split_of_isAlgClosed C k)
      (IsMultifusionCategory.semisimple (k := k)) (IsMultifusionCategory.semisimple (k := k))
      (IsMultifusionCategory.semisimple (k := k)) e ?_
    intro i j
    let r := S.underlyingRepIso (x i) ≪≫ S.property.ι.mapIso (SimpleClass.mapRepIso f.inverse (a i))
    let s := T.underlyingRepIso (y j) ≪≫ T.property.ι.mapIso (SimpleClass.mapRepIso g.inverse (b j))
    exact (tensorIso r s).symm ≪≫ (h.repIso (S.simpleEquiv (x i), T.simpleEquiv (y j))).symm
  exact ⟨(P.lift H).obj.asEquivalence, (P.lift H).property.2,
    ⟨DeligneTensorProduct.monoidalLift H⟩, ⟨P.liftIso H⟩⟩

end CatLib.ClosedSimpleClasses.ExactFactorization
