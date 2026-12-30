/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-18 23:38:32 +08:00
-/
module

public import CatLib.FusionCategory.Braid.MaximalGauging
public import CatLib.FusionCategory.Composition.SimpleImage
public import CatLib.FusionCategory.Core.Characteristic

/-! # Maximal Tannakian subcategories and weak anisotropy of neutral components -/

@[expose] public section
noncomputable section
namespace CatLib.CrossedBraiding
open CategoryTheory MonoidalCategory
open scoped Classical
set_option backward.isDefEq.respectTransparency false

open FusionCenter FusionGrading
attribute [local instance] neutralFusionCategory Abelian.hasFiniteBiproducts
universe u
variable {k G : Type u} [Field k] [IsAlgClosed k] [Group G]
    {C : Type (u+1)} [Category.{u} C] [FusionCategory k C]
    [Fintype (SimpleClass C)] {γ : FusionGrading k C G}

    [CategoricalGroupAction G C] [TensorGroupAction k G C] (B : CrossedBraiding γ)
open CategoricalGroupAction EquivariantObject
set_option backward.isDefEq.respectTransparency.instanceSearchTypes false

open Functor.LaxMonoidal Functor.OplaxMonoidal Functor.Monoidal
set_option quotPrecheck false
set_option maxHeartbeats 850000
local notation "D" => γ.Component 1
local notation "P" => γ.component k C 1
local notation "U" => (γ.component k C 1).ι
variable [Fintype G]

attribute [local instance] ClosedSimpleClasses.fusionCategory
variable [CharZero k] [NeZero (Fintype.card G : k)]
local notation "Q" => EquivariantObject G C

open ClosedSimpleClasses FusionSeries
variable {M : Type (u+1)} [CategoryTheory.Category.{u} M] [BraidedFusionCategory k M]
    [Fintype (SimpleClass M)]


/-- A presentation of a maximal Tannakian subcategory always exists. -/
theorem maximal_embedding (k : Type u) [Field k] [IsAlgClosed k] [CharZero k]
    (M : Type (u+1)) [CategoryTheory.Category.{u} M] [BraidedFusionCategory k M]
    [Fintype (SimpleClass M)] :
    ∃ (G : Type u) (_ : Group G) (_ : Fintype G) (j : LinearBraidedEmbedding k (FDRep k G) M),
      Maximal Tannakian (image j) := by
  obtain ⟨G,g,f,j,b⟩ := exists_maximal_representation (k := k) (C := M)
  refine ⟨G,g,f,j,image_even j,?_⟩
  intro T t le
  by_contra h
  have lt := strictMono_fpDim (lt_of_le_not_ge le h)
  rw [image_dim,Nat.card_eq_fintype_card] at lt
  exact lt.not_ge (b T t)

variable (j : LinearBraidedEmbedding k (FDRep k G) M)
    (e : letI := B.gauging; LinearBraidedEquivalence k M (EquivariantObject G C))

/-- Maximality by inclusion suffices. The representation subcategory is
required to become trivial after forgetting the equivariant structures. -/
theorem neutral_weaklyAnisotropic (max : Maximal Tannakian (image j))
    (ker : letI := B.gauging; ∀ V, IsSumOfTensorUnits (e.equiv.functor.obj (j.F.obj V)).obj) :
    letI := B.neutralBraidedFusion
    WeaklyAnisotropic k (γ.Component 1) := by
  let := B.gauging
  let := B.neutralBraided
  let := B.gaugedFusion
  let := B.neutralBraidedFusion
  let := SimpleClass.fintype k (Q)
  let := SimpleClass.fintype k (D)
  intro S stable tan
  by_contra ne
  obtain ⟨T,t,lt,contains⟩ := B.larger_tannakian_containing_kernel S stable tan ne
  let := T.inheritedSymmetry t.1
  let := SymmetricFusionCategory.ofExisting k T.Category
  let := SimpleClass.fintype k T.Category
  let l : LinearBraidedEmbedding k T.Category M :=
    { F := T.property.ι ⋙ e.symm.equiv.functor
      ff := T.property.fullyFaithfulι.comp e.symm.equiv.fullyFaithfulFunctor }
  let R := FusionImage.classes k l.F l.ff
  have rt : R.Tannakian := tannakian_image l ((T.tannakian_iff t.1).mp t)
  have le : image j ≤ R := by
    apply (property_le_iff ..).mp
    intro X hx
    obtain ⟨V,⟨i⟩⟩ := (FusionImage.property k j.F j.ff _).mp hx
    apply (FusionImage.property k l.F l.ff _).mpr
    exact ⟨⟨e.equiv.functor.obj (j.F.obj V),contains _ (ker V)⟩,
      ⟨e.equiv.unitIso.symm.app _ ≪≫ i⟩⟩
  have d := strictMono_fpDim.monotone (max.2 rt le)
  rw [image_dim,Nat.card_eq_fintype_card,show R.fpDim = T.fpDim from FusionImage.fpDim k l.F l.ff] at d
  exact lt.not_ge d

omit [Fintype (SimpleClass M)] in
include e in
theorem neutral_weak (weak : IsWeaklyGroupTheoreticalFusion k M) :
    IsWeaklyGroupTheoreticalFusion k (γ.Component 1) := by
  let := B.gauging
  let := B.gaugedFusion
  let F := e.equiv.functor ⋙ EquivariantObject.forget G C
  let := isTensorFunctor_of_fusion k F
  exact (weak.quotient F (EquivariantObject.dominant_forget e.equiv)).of_full (U)

omit [CharZero k] [Fintype (SimpleClass M)] in
include e in
theorem neutral_integral (int : IsIntegralFusion (C := M) k) :
    IsIntegralFusion (C := γ.Component 1) k := by
  let := B.gauging
  let := B.gaugedFusion
  let F := e.equiv.functor ⋙ EquivariantObject.forget G C
  intro X
  rw [← fusionFPDim_map k (U) (fun X Y => (μIso (U) X Y).symm) (εIso (U)).symm]
  exact quotient_integral int F (EquivariantObject.dominant_forget e.equiv) _

end CatLib.CrossedBraiding
