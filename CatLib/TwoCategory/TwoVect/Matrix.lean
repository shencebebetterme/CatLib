/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-12 16:05:04 +08:00
-/
module

public import CatLib.TwoCategory.TwoVect.Evaluation
public import CatLib.TwoCategory.Semisimple
public import CatLib.CategoryTheory.Abelian.ProjectiveGeneratorCriterion
public import CatLib.FusionCategory.Equivalence

/-! # Linear functors as matrices of vector spaces

For split 2-vector spaces, the matrix of a functor has entry
`Hom(Tⱼ,F(Sᵢ))` in bidegree `(i,j)`. This identifies the hom category
with graded vector spaces on the product set, giving local finite
semisimplicity over an algebraically closed field.
-/

@[expose] public section
noncomputable section
namespace CatLib.TwoCategory.TwoVect
open CategoryTheory Limits DeligneTensorProduct
universe u
variable {k : Type u} [Field k]

section Rows
variable (k) (I J : Type u) [Finite I] [Finite J]

/-- Assemble a finite family of graded spaces into a bigraded space. -/
def assemble : (I → GradedVec k J) ⥤ GradedVec k (I × J) where
  obj V := ⟨Discrete.functor (fun p => (V p.1).obj.obj ⟨p.2⟩),
    Set.toFinite _, fun p => (V p.1).property.2 p.2⟩
  map f := ObjectProperty.homMk (Discrete.natTrans fun p => (f p.as.1).hom.app ⟨p.as.2⟩)
  map_id _ := by apply ObjectProperty.hom_ext; apply NatTrans.ext; rfl
  map_comp _ _ := by apply ObjectProperty.hom_ext; apply NatTrans.ext; rfl

/-- Taking rows is inverse to assembling them. -/
def rowEquivalence : (I → GradedVec k J) ≌ GradedVec k (I × J) := by
  let A := assemble k I J
  letI : A.Faithful := ⟨fun {V W f g} h => by
    funext i
    apply ObjectProperty.hom_ext
    apply NatTrans.ext
    funext j
    exact congrArg (fun t : A.obj V ⟶ A.obj W => t.hom.app ⟨(i,j.as)⟩) h⟩
  letI : A.Full := ⟨fun {V W} h => by
    refine ⟨fun i => ObjectProperty.homMk (Discrete.natTrans fun j => h.hom.app ⟨(i,j.as)⟩), ?_⟩
    apply ObjectProperty.hom_ext
    apply NatTrans.ext
    rfl⟩
  letI : A.EssSurj := ⟨fun W => by
    let V (i : I) : GradedVec k J :=
      ⟨Discrete.functor (fun j => W.obj.obj ⟨(i,j)⟩),
        Set.toFinite _, fun j => W.property.2 (i,j)⟩
    refine ⟨V, ⟨ObjectProperty.isoMk _ ?_⟩⟩
    exact Discrete.natIso (fun p => Iso.refl (W.obj.obj p))⟩
  letI : A.IsEquivalence := {}
  exact A.asEquivalence

end Rows

variable (X Y : TwoVect.{u,u+1} k)

/-- The row indexed by `i` is the graded multiplicity space of the image
of the corresponding simple object. -/
def matrixEquivalence (sx : IsSplit k X) (sy : IsSplit k Y) :
    (X ⟶ Y) ≌ GradedVec k (simpleLabels.{u} X × simpleLabels.{u} Y) :=
  (evaluationEquivalence sx Y).trans <|
    (Pi.equivalenceOfEquiv (fun _ : SimpleClass X => Y.carrier) (labels X)).symm.trans <|
    (Equivalence.pi (fun _ : simpleLabels.{u} X =>
      SimpleClass.gradedEquivalence (labels Y) sy Y.semisimple)).trans <|
    rowEquivalence k _ _

variable (sx : IsSplit k X) (sy : IsSplit k Y)

instance matrixAdditive : (matrixEquivalence X Y sx sy).functor.Additive where
  map_add {F G} {η θ} := by
    ext i a
    exact Preadditive.comp_add _ _ _ _ _ _

instance matrixLinear : (matrixEquivalence X Y sx sy).functor.Linear k where
  map_smul η r := by
    ext i a
    exact Linear.comp_smul _ _ _ _ _ _

variable [IsAlgClosed k]

/-- Kernels and cokernels of 2-cells are computed in the matrix category. -/
instance homAbelian : Abelian (X ⟶ Y) := by
  let E := matrixEquivalence X Y (split_of_isAlgClosed X k) (split_of_isAlgClosed Y k)
  letI : HasFiniteProducts (X ⟶ Y) :=
    ⟨fun _ => Adjunction.hasLimitsOfShape_of_equivalence E.functor⟩
  exact abelianOfEquivalence E.functor

instance locallyFiniteSemisimple : LocallyFiniteSemisimple k (TwoVect.{u,u+1} k) where
  toLocallyLinear := locallyLinear
  finite A B := FiniteAbelianCategory.ofLinearEquivalence k
    (matrixEquivalence A B (split_of_isAlgClosed A k) (split_of_isAlgClosed B k))
  semisimple {A B} := isFiniteSemisimple_of_equivalence
    (matrixEquivalence A B (split_of_isAlgClosed A k) (split_of_isAlgClosed B k))
      (GradedVec.semisimple k)

end CatLib.TwoCategory.TwoVect
