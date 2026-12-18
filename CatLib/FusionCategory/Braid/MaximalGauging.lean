/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-18 22:48:54 +08:00
-/
module

public import CatLib.FusionCategory.Grading.LiftCore
public import CatLib.FusionCategory.Grading.MaximalTannakian
public import CatLib.FusionCategory.Braid.Gauging
public import CatLib.FusionCategory.Grading.FusionQuotients
public import CatLib.FusionCategory.Grading.FaithfulDeequivariantization

/-! # Property F for integral weakly group-theoretical gaugings of maximal order -/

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

open ArtinBraid ClosedSimpleClasses
variable {M : Type (u+1)} [CategoryTheory.Category.{u} M] [BraidedFusionCategory k M]
    [Fintype (SimpleClass M)]

theorem dominant_forget {G M C : Type*} [Group G] [Fintype G] [Category* M] [Category* C]
    [Abelian C] [CategoricalGroupAction G C] (e : M ≌ EquivariantObject G C) :
    IsDominant (e.functor ⋙ EquivariantObject.forget G C) := by
  intro X
  let Y := (induction G C).obj X
  let u := (EquivariantObject.forget G C).mapIso (e.counitIso.app Y)
  refine ⟨e.inverse.obj Y,X,inductionι G X ≫ u.inv,𝟙 X,?_,inferInstance⟩
  have r : (inductionι G X ≫ u.inv) ≫ u.hom ≫ inductionπ G X = 𝟙 X := by
    rw [Category.assoc,Iso.inv_hom_id_assoc,inductionι_π]
  exact mono_of_mono_fac r

omit [CharZero k] [Fintype (SimpleClass M)] in
theorem quotient_integral (int : IsIntegralFusion (C := M) k) (F : M ⥤ C)
    [F.Additive] [F.Monoidal] (dom : IsDominant F) : IsIntegralFusion (C := C) k := by
  intro X
  obtain ⟨Y,T,i,p,_,_⟩ := dom X
  let S := integralClasses k C
  have hy : S.property (F.obj Y) := by
    apply (integralClasses_iff k _).mpr
    rw [fusionFPDim_map k F (fun V W => (μIso F V W).symm) (εIso F).symm]
    exact int Y
  exact (integralClasses_iff k _).mp (S.property.prop_of_epi p (S.property.prop_of_mono i hy))

/-- Maximality of the gauging group forces the neutral component to
be pointed. This gives property F by the eight-copy argument. -/
theorem maximal_gauging (int : IsIntegralFusion (C := M) k)
    (weak : IsWeaklyGroupTheoreticalFusion k M) (nd : IsMugerNondegenerate M)
    (bound : TannakianBound k M (Fintype.card G))
    (e : letI := B.gauging; LinearBraidedEquivalence k M (EquivariantObject G C)) :
    PropertyF M := by
  let := B.gauging
  let := B.neutralBraided
  let := B.gaugedFusion
  let := B.neutralBraidedFusion
  let := SimpleClass.fintype k (Q)
  let := SimpleClass.fintype k (D)
  let F := e.equiv.functor ⋙ EquivariantObject.forget G C
  let := isTensorFunctor_of_fusion k F
  have dom := dominant_forget e.equiv
  have w := weak.quotient F dom
  have a := quotient_integral int F dom
  have n := (B.gauging_nondegenerate_iff.mp (nd.of_equivalence e.equiv.functor)).2
  apply PropertyF.of_faithful e.equiv.functor
  apply B.pointed_gauging a _ n
  by_contra np
  have d : IsIntegralFusion (C := γ.Component 1) k := by
    intro X
    rw [← fusionFPDim_map k (U) (fun X Y => (μIso (U) X Y).symm) (εIso (U)).symm]
    exact a _
  have wd : IsWeaklyGroupTheoreticalFusion k (γ.Component 1) := w.of_full (U)
  obtain ⟨S,stable,tan,ne⟩ := characteristic_tannakian d wd np
  obtain ⟨T,t,b⟩ := B.larger_tannakian S stable tan ne
  exact b.not_ge (bound.transfer e T t)

end CatLib.CrossedBraiding
