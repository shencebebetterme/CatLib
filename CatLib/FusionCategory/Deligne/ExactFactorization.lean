/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-17 22:22:21 +08:00
-/
module

public import CatLib.FusionCategory.ExactFactorization
public import CatLib.FusionCategory.Deligne.TensorExtension
public import CatLib.FusionCategory.ImageDecomposition

/-! # Exact factorizations in braided fusion categories

Gelaki, Corollary 3.9. Multiplication gives a linear tensor equivalence
from the componentwise fusion Deligne product. The monodromy between
the two factors can be a nontrivial scalar.
-/

@[expose] public section
noncomputable section
open CategoryTheory MonoidalCategory Limits
namespace CatLib.ClosedSimpleClasses.ExactFactorization
open DeligneTensorProduct
attribute [local instance] Abelian.hasFiniteBiproducts fusionCategory fusionProductCategory
set_option backward.isDefEq.respectTransparency false
universe u
variable {k : Type u} [Field k] [IsAlgClosed k] {C : Type (u+1)} [CategoryTheory.Category.{u} C]
    [BraidedFusionCategory k C] [Fintype (SimpleClass C)] {S T : ClosedSimpleClasses k C}

@[instance_reducible] def subBraided (A : ClosedSimpleClasses k C) :
    BraidedFusionCategory k A.Category := BraidedFusionCategory.ofExisting k _
attribute [local instance] subBraided

/-- Multiplication on the factors, with the middle interchange supplied by the braiding. -/
def multiplication (S T : ClosedSimpleClasses k C) : RightExactBilinearFunctor k S.Category T.Category C :=
  FusionImage.pairBilinear k S.property.ι T.property.ι

instance (S T : ClosedSimpleClasses k C) : (multiplication S T).obj.Monoidal :=
  inferInstanceAs (S.property.ι.prod T.property.ι ⋙ tensor C).Monoidal

variable (h : S.ExactFactorization T)

include h in
theorem isEquivalence_lift {Q : Type (u+1)} [CategoryTheory.Category.{u} Q] [Abelian Q] [Linear k Q]
    (P : DeligneTensorProduct.{u,u+1} k S.Category T.Category Q) :
    (P.lift (multiplication S T)).obj.IsEquivalence := by
  let a := DeligneTensorProduct.labelEquiv k S.Category
  let b := DeligneTensorProduct.labelEquiv k T.Category
  let e := ((a.trans S.simpleEquiv).prodCongr (b.trans T.simpleEquiv)).trans h.labelEquiv
  refine P.isEquivalence_lift_of_simplePairs (multiplication S T) a b
    (split_of_isAlgClosed _ k) (split_of_isAlgClosed _ k) (split_of_isAlgClosed C k)
    (IsMultifusionCategory.semisimple (k := k)) (IsMultifusionCategory.semisimple (k := k))
    (IsMultifusionCategory.semisimple (k := k)) e ?_
  intro i j
  exact (tensorIso (S.underlyingRepIso (a i)) (T.underlyingRepIso (b j))).symm ≪≫
    (h.repIso (S.simpleEquiv (a i), T.simpleEquiv (b j))).symm

include h in
/-- The fusion Deligne product with its usual componentwise tensor product. -/
theorem tensor_equivalence :
    ∃ E : FusionProduct k S.Category T.Category ≌ C, E.functor.Linear k ∧
      Nonempty E.functor.Monoidal ∧
      Nonempty ((ofFusion k S.Category T.Category).tensor.obj ⋙ E.functor ≅
        S.property.ι.prod T.property.ι ⋙ tensor C) := by
  let P := ofFusion k S.Category T.Category
  let H := multiplication S T
  let := h.isEquivalence_lift P
  exact ⟨(P.lift H).obj.asEquivalence, (P.lift H).property.2,
    ⟨DeligneTensorProduct.monoidalLift H⟩, ⟨P.liftIso H⟩⟩

end CatLib.ClosedSimpleClasses.ExactFactorization
