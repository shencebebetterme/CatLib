/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-09 17:57:16 +08:00
-/
module

public import CatLib.Models.GradedVec.Deligne
public import CatLib.CategoryTheory.Semisimple.GradedEquivalence
public import CatLib.TensorCategory.Basic

/-! # Existence of the Deligne product of finite split semisimple categories

The model is graded by pairs of simple labels. On objects the exterior bifunctor
takes tensor products of the two multiplicity spaces in each bidegree.
See EGNO, *Tensor Categories*, §1.11 and §4.6.
-/

@[expose] public section
noncomputable section
open CategoryTheory CategoryTheory.Limits
namespace CatLib.DeligneTensorProduct
universe u
variable {k I J : Type u} [Field k] [Finite I] [Finite J]
  {C D : Type (u+1)} [Category.{u} C] [Category.{u} D]
  [Abelian C] [Abelian D] [Linear k C] [Linear k D] [LocallyFinite k C] [LocallyFinite k D]
  (c : I ≃ SimpleClass C) (d : J ≃ SimpleClass D)
attribute [local instance] Abelian.hasFiniteBiproducts

/-- The pure tensor of multiplicity spaces, as a linear functor on tensor-product Hom spaces. -/
def multiplicityTensor : LinearTensorProduct k C D ⥤ GradedVec k (I × J) :=
  LinearTensorProduct.map k (SimpleClass.multiplicities c) (SimpleClass.multiplicities d) ⋙
    GradedVec.exteriorEmbedding

instance : (multiplicityTensor (k := k) c d).Additive := by unfold multiplicityTensor; infer_instance
instance : (multiplicityTensor (k := k) c d).Linear k := by unfold multiplicityTensor; infer_instance

variable (sc : IsSplit k C) (sd : IsSplit k D)
  (hc : ∀ X : C, IsFiniteSemisimple X) (hd : ∀ Y : D, IsFiniteSemisimple Y)

/-- The multiplicity tensor of two simple representatives is a line in their joint degree. -/
def multiplicityTensorRepIso (i : I) (j : J) :
    (multiplicityTensor (k := k) c d).obj ⟨(c i).rep, (d j).rep⟩ ≅ GradedVec.line k (i,j) :=
  let T := LinearTensorProduct.exterior k (GradedVec k I) (GradedVec k J) ⋙ GradedVec.exteriorEmbedding
  T.mapIso ((SimpleClass.multiplicitiesRepIso c sc i).prod
    (SimpleClass.multiplicitiesRepIso d sd j)) ≪≫ GradedVec.exteriorLineIso i j

/-- Pure pairs embed fully faithfully as their graded multiplicity spaces. -/
def fullyFaithfulMultiplicityTensor : (multiplicityTensor (k := k) c d).FullyFaithful := by
  let F := SimpleClass.gradedEquivalence c sc hc
  let G := SimpleClass.gradedEquivalence d sd hd
  exact (LinearTensorProduct.fullyFaithfulMap k
    (SimpleClass.multiplicities c) (SimpleClass.multiplicities d)
    F.fullyFaithfulFunctor G.fullyFaithfulFunctor).comp GradedVec.fullyFaithfulExteriorEmbedding

include sc sd in
/-- Finite sums of pure pairs generate the category graded by pairs of simple labels. -/
theorem multiplicityTensor_generates (Z : GradedVec k (I × J)) :
    ∃ (n : ℕ) (s : Fin n → LinearTensorProduct k C D),
      Nonempty ((⨁ fun i => (multiplicityTensor c d).obj (s i)) ≅ Z) := by
  let L := multiplicityTensor (k := k) c d
  let := Fintype.ofFinite (GradedVec.BasisIndex k Z)
  let b := (Fintype.equivFin (GradedVec.BasisIndex k Z)).symm
  let v (i : Fin _) : LinearTensorProduct k C D := ⟨(c (b i).1.1).rep, (d (b i).1.2).rep⟩
  exact ⟨_, v, ⟨biproduct.mapIso (f := fun i => L.obj (v i))
    (fun i => multiplicityTensorRepIso c d sc sd (b i).1.1 (b i).1.2) ≪≫
      (GradedVec.homogeneousBasisIso k Z b).symm⟩⟩

/-- The product of finite split semisimple linear abelian categories exists.
The two numberings specify the grading of the output and impose no tensor structure. -/
def ofSplitSemisimple : DeligneTensorProduct.{u,u+1} k C D (GradedVec k (I × J)) := by
  let (X : C) : Projective X := ((SimpleClass.gradedEquivalence c sc hc).map_projective_iff X).mp inferInstance
  let (Y : D) : Projective Y := ((SimpleClass.gradedEquivalence d sd hd).map_projective_iff Y).mp inferInstance
  exact ofSemisimpleGenerators k (multiplicityTensor c d) (fullyFaithfulMultiplicityTensor c d sc sd hc hd)
    (multiplicityTensor_generates c d sc sd)

/-- The constructed exterior bifunctor has the specified action on elementary pairs. -/
def ofSplitSemisimpleTensorIso :
    (ofSplitSemisimple c d sc sd hc hd).tensor.obj ≅
      LinearTensorProduct.exterior k C D ⋙ multiplicityTensor c d := by
  let (X : C) : Projective X := ((SimpleClass.gradedEquivalence c sc hc).map_projective_iff X).mp inferInstance
  let (Y : D) : Projective Y := ((SimpleClass.gradedEquivalence d sd hd).map_projective_iff Y).mp inferInstance
  exact exteriorOfGeneratorsIso k _

variable {P : Type (u+1)} [Category.{u} P] [Abelian P] [Linear k P]
  (T : DeligneTensorProduct.{u,u+1} k C D P)

/-- Pairs of simple labels classify the simples of every model of the Deligne product. -/
def simpleEquiv : I × J ≃ SimpleClass P :=
  (GradedVec.simpleClassEquiv k).trans
    (SimpleClass.equivOfEquivalence ((ofSplitSemisimple c d sc sd hc hd).comparison T))

/-- The class indexed by a pair is represented by the exterior product of the two simples. -/
def simpleEquivRepIso (p : I × J) :
    (simpleEquiv c d sc sd hc hd T p).rep ≅ T.tensor.obj.obj ((c p.1).rep, (d p.2).rep) := by
  let S := ofSplitSemisimple c d sc sd hc hd
  let E := S.comparison T
  let X := ((c p.1).rep, (d p.2).rep)
  let e : S.tensor.obj.obj X ≅ GradedVec.line k p :=
    (ofSplitSemisimpleTensorIso c d sc sd hc hd).app X ≪≫ multiplicityTensorRepIso c d sc sd p.1 p.2
  exact SimpleClass.mapRepIso E.functor (GradedVec.simpleClassEquiv k p) ≪≫
    E.functor.mapIso (SimpleClass.repOfIso (GradedVec.line k p) ≪≫ e.symm) ≪≫
      (S.comparisonTensorIso T).app X

section Multifusion
variable (k) [IsAlgClosed k] (E F : Type (u+1)) [Category.{u} E] [Category.{u} F]
  [MultifusionCategory k E] [MultifusionCategory k F]

/-- A finite numbering of the simple classes, in the universe of the Hom spaces. -/
def simpleLabels (E : Type*) [Category* E] [HasZeroMorphisms E] :=
  ULift.{u} (Fin (Nat.card (SimpleClass E)))

instance (E : Type*) [Category* E] [HasZeroMorphisms E] : Finite (simpleLabels.{u} E) :=
  inferInstanceAs (Finite (ULift (Fin _)))

/-- Identify the finite numbering with the actual simple isomorphism classes. -/
def labelEquiv (H : Type (u+1)) [Category.{u} H] [MultifusionCategory k H] :
    simpleLabels.{u} H ≃ SimpleClass H := by
  let := FiniteAbelianCategory.finite_simples (k := k) (C := H)
  let := Fintype.ofFinite (SimpleClass H)
  exact Equiv.ulift.trans (Fintype.equivFinOfCardEq (Nat.card_eq_fintype_card.symm)).symm

/-- Over an algebraically closed field the underlying abelian categories of any two
multifusion categories have a Deligne product. The construction requires no pivot or braiding. -/
def ofMultifusion : DeligneTensorProduct.{u,u+1} k E F
    (GradedVec k (simpleLabels.{u} E × simpleLabels.{u} F)) :=
  ofSplitSemisimple (labelEquiv k E) (labelEquiv k F) (split_of_isAlgClosed E k)
    (split_of_isAlgClosed F k) (IsMultifusionCategory.semisimple (k := k))
      (IsMultifusionCategory.semisimple (k := k))

end Multifusion
end CatLib.DeligneTensorProduct
