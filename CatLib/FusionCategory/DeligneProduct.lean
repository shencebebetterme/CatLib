module

public import CatLib.CategoryTheory.Linear.MatrixTensor
public import CatLib.CategoryTheory.Linear.MonoidalTensorProduct
public import CatLib.FusionCategory.Dimension.Deligne
public import CatLib.FusionCategory.Equivalence

/-! # The Deligne tensor product of fusion categories

Finite formal sums of pure pairs carry componentwise tensor product and
duals. The multiplicity-space equivalence with vector spaces graded by pairs
of simple labels supplies the abelian and semisimple structures. The
resulting fusion category realizes the Deligne universal property.
See EGNO, *Tensor Categories*, §§1.11 and 4.6.
-/

@[expose] public section
noncomputable section
open CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory
namespace CatLib.DeligneTensorProduct
universe u
set_option backward.isDefEq.respectTransparency false
attribute [local instance] Abelian.hasFiniteBiproducts
variable (k : Type u) [Field k] [IsAlgClosed k] (C D : Type (u+1)) [Category.{u} C] [Category.{u} D]
  [FusionCategory k C] [FusionCategory k D]

/-- The fusion Deligne model, with finite families of pure pairs as objects. -/
abbrev FusionProduct := Mat_ (LinearTensorProduct k C D)

local notation "Q" => FusionProduct k C D
local notation "L" => LinearTensorProduct k C D
local notation "c" => labelEquiv k C
local notation "d" => labelEquiv k D
/-- The underlying graded model, indexed by pairs of simple labels. -/
abbrev GradedProduct := GradedVec k (simpleLabels.{u} C × simpleLabels.{u} D)
local notation "G" => GradedProduct k C D

/-- Forgetting the monoidal structure identifies the matrix model with the graded model. -/
def gradedProductEquivalence : Q ≌ G :=
  AdditiveEnvelope.equivalenceOfGenerators (multiplicityTensor (k := k) c d)
    (fullyFaithfulMultiplicityTensor c d (split_of_isAlgClosed C k) (split_of_isAlgClosed D k)
      (IsMultifusionCategory.semisimple (k := k)) (IsMultifusionCategory.semisimple (k := k)))
    (multiplicityTensor_generates c d (split_of_isAlgClosed C k) (split_of_isAlgClosed D k))

instance : (gradedProductEquivalence k C D).functor.Additive :=
  inferInstanceAs (Mat_.lift (multiplicityTensor (k := k) c d)).Additive
instance : (gradedProductEquivalence k C D).functor.Linear k :=
  inferInstanceAs ((Mat_.lift (multiplicityTensor (k := k) c d)).Linear k)

/-- The matrix tensor unit corresponds to the graded line indexed by the two tensor units. -/
def gradedUnitIso : (gradedProductEquivalence k C D).functor.obj (𝟙_ Q) ≅
    GradedVec.line k ((c).symm (fusionUnitClass k), (d).symm (fusionUnitClass k)) := by
  let i := (c).symm (fusionUnitClass k)
  let j := (d).symm (fusionUnitClass k)
  let a : ((c) i).rep ≅ 𝟙_ C := eqToIso (congrArg SimpleClass.rep ((c).apply_symm_apply _)) ≪≫ fusionUnitClassRepIso k
  let b : ((d) j).rep ≅ 𝟙_ D := eqToIso (congrArg SimpleClass.rep ((d).apply_symm_apply _)) ≪≫ fusionUnitClassRepIso k
  let w : (𝟙_ L) ≅ (⟨((c) i).rep, ((d) j).rep⟩ : L) := LinearTensorProduct.pureIso a.symm b.symm
  exact (Mat_.embeddingLiftIso (multiplicityTensor (k := k) c d)).app (𝟙_ L) ≪≫
    (multiplicityTensor (k := k) c d).mapIso w ≪≫
    multiplicityTensorRepIso c d (split_of_isAlgClosed C k) (split_of_isAlgClosed D k) i j

/-- The inherited matrix category is a fusion category for every pair of fusion categories
over an algebraically closed field. Its tensor product and rigid structure are componentwise on pairs. -/
@[instance_reducible] def fusionProductCategory : FusionCategory k Q := by
  let e := gradedProductEquivalence k C D
  letI := abelianOfEquivalence e.functor
  have ss := isFiniteSemisimple_of_equivalence e (GradedVec.semisimple k)
  letI : Finite (SimpleClass G) := Finite.of_equiv _ (GradedVec.simpleClassEquiv k)
  letI : Finite (SimpleClass Q) := Finite.of_equiv (SimpleClass G) (SimpleClass.equivOfEquivalence e).symm
  letI : LocallyFinite k Q := {
    hom_finite X Y := FiniteDimensional.of_injective (e.functor.mapLinearMap k) e.functor.map_injective
    finite_length X := (ss X).hasFiniteLength }
  letI : IsMultitensorCategory k Q := {}
  letI : Simple (e.functor.obj (𝟙_ Q)) := Simple.of_iso (gradedUnitIso k C D)
  letI : Simple (𝟙_ Q) := e.functor.simple_of_simple_obj _
  letI := IsFusionCategory.ofSemisimple k Q ss (split_of_isAlgClosed Q k (𝟙_ Q))
  exact FusionCategory.ofExisting k Q

attribute [local instance] fusionProductCategory

/-- The abelian universal property of the fusion product. -/
def ofFusion : DeligneTensorProduct.{u,u+1} k C D Q := by
  let (X : C) : Projective X := FusionCategory.projective k X
  let (X : D) : Projective X := FusionCategory.projective k X
  let (X : Q) : Projective X := FusionCategory.projective k X
  apply ofSemisimpleGenerators k (Mat_.embedding L) (Functor.FullyFaithful.ofFullyFaithful _)
  intro M
  let e := (Fintype.equivFin M.ι).symm
  exact ⟨_, fun i => M.X (e i), ⟨biproduct.whiskerEquiv (g := fun i => (Mat_.embedding L).obj (M.X i)) e (fun _ => Iso.refl _) ≪≫
    (Mat_.isoBiproductEmbedding M).symm⟩⟩

/-- The universal exterior bifunctor agrees with the one-by-one matrix on each pure pair. -/
def ofFusionExteriorIso :
    (ofFusion k C D).tensor.obj ≅ LinearTensorProduct.exterior k C D ⋙ Mat_.embedding L := by
  let (X : C) : Projective X := FusionCategory.projective k X
  let (X : D) : Projective X := FusionCategory.projective k X
  let (X : Q) : Projective X := FusionCategory.projective k X
  exact exteriorOfGeneratorsIso k (Mat_.embedding L)

/-- The exterior bifunctor for the constructed model is strong monoidal. -/
instance : (ofFusion k C D).tensor.obj.Monoidal := Functor.Monoidal.transport (ofFusionExteriorIso k C D).symm

/-- Unconditional multiplicativity of the global FP dimension of the constructed fusion product. -/
theorem fusionProduct_globalFPDim :
    fusionGlobalFPDim (C := Q) k = fusionGlobalFPDim (C := C) k * fusionGlobalFPDim (C := D) k :=
  (ofFusion k C D).globalFPDim

/-- FP dimensions multiply on exterior products of arbitrary objects. -/
theorem fusionProduct_objFPDim (X : C) (Y : D) :
    fusionFPDim k ((ofFusion k C D).tensor.obj.obj (X,Y)) = fusionFPDim k X * fusionFPDim k Y :=
  RightExactBilinearFunctor.fpDim_obj k _ _ _

end CatLib.DeligneTensorProduct
