/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-24 00:07:15 +08:00
-/
module

public import CatLib.FusionCategory.Deligne.Goursat
public import CatLib.FusionCategory.Grading.FaithfulSimple

/-! # Simple tensor generators in Deligne products

A fusion subcategory projecting onto both factors is a fiber product
over a common quotient of the two universal grading groups. Coprimality
forces that quotient to be trivial. Conversely, a simple generator must
generate the product grading.
-/

@[expose] public section
noncomputable section
namespace CatLib
open CategoryTheory MonoidalCategory Limits
open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 900000

theorem Subgrading.order_dvd_universal {I A G : Type*} [Ring A] [Group G]
    {B : BasedRingData I A} (d : Subgrading B G) (full : ∀ i, i ∈ d.carrier)
    (g : G) : orderOf g ∣ Nat.card B.UniversalGradingGroup := by
  let δ : B.toPositiveBasis.Grading G :=
    ⟨fun i => d.degree ⟨i,full i⟩,fun i j l h =>
      d.mul (i := ⟨i,full i⟩) (j := ⟨j,full j⟩) (x := ⟨l,full l⟩) h⟩
  obtain ⟨i,rfl⟩ := d.surj g
  change orderOf (δ.degree i.val) ∣ _
  rw [← δ.lift_degree]
  exact (orderOf_map_dvd _ _).trans (orderOf_dvd_natCard _)

theorem PairSupport.full_of_coprime {I J A B : Type*} [Ring A] [Ring B]
    {R : BasedRingData I A} {S : BasedRingData J B} (P : PairSupport R S)
    (left : ∀ i, i ∈ P.left) (right : ∀ j, j ∈ P.right)
    (cop : (Nat.card R.UniversalGradingGroup).Coprime (Nat.card S.UniversalGradingGroup))
    (i : I) (j : J) : P.rel i j := by
  have one (g : P.Block) : g = 1 := orderOf_eq_one_iff.mp
    ((cop.of_dvd_left (P.fst.order_dvd_universal left g)).eq_one_of_dvd
      (P.snd.order_dvd_universal right g))
  rw [← P.fiberProduct_eq]
  exact ⟨left i,right j,(one _).trans (one _).symm⟩

namespace PairLabels
variable {k : Type*} [Field k] [IsAlgClosed k] {C D E : Type*} [Category* C] [Category* D]
  [Category* E] [FusionCategory k C] [FusionCategory k D] [FusionCategory k E]
  [Fintype (SimpleClass C)] [Fintype (SimpleClass D)] [Fintype (SimpleClass E)]
local notation "R" => fusionBasedRingData (C := C) k
local notation "S" => fusionBasedRingData (C := D) k
local notation "T" => fusionBasedRingData (C := E) k
local notation "U" => fusionUniversalGradingGroup k C
local notation "V" => fusionUniversalGradingGroup k D
variable (L : PairLabels k C D E)

theorem generates_of_coprime {i : SimpleClass C} {j : SimpleClass D}
    (hi : TensorGenerates {i}) (hj : TensorGenerates {j})
    (cop : (Nat.card U).Coprime (Nat.card V)) : TensorGenerates {L.equiv (i,j)} := by
  let W := ClosedSimpleClasses.generated k {L.equiv (i,j)}
  let P := L.support W
  have mem : P.rel i j := by
    change W.mem (L.equiv (i,j))
    exact .of_mem rfl
  have left (x) : x ∈ P.left := (R).generated_subset P.left_closed
    (Set.singleton_subset_iff.mpr ⟨j,mem⟩) ((tensorGenerates_iff_generated k _).mp hi x)
  have right (y) : y ∈ P.right := (S).generated_subset P.right_closed
    (Set.singleton_subset_iff.mpr ⟨i,mem⟩) ((tensorGenerates_iff_generated k _).mp hj y)
  apply (tensorGenerates_iff_generated k _).mpr
  intro z
  obtain ⟨⟨x,y⟩,rfl⟩ := L.equiv.surjective z
  exact P.full_of_coprime left right cop x y

theorem coprime_of_generator {z : SimpleClass E} (gen : TensorGenerates {z})
    (L : PairLabels k C D E) : (Nat.card U).Coprime (Nat.card V) := by
  let a := fusionUniversalGrading k C
  let b := fusionUniversalGrading k D
  let d : FusionGrading k E (U × V) := {
    degree := fun i => (a.degree (L.equiv.symm i).1,b.degree (L.equiv.symm i).2)
    mul_degree := by
      intro x y z
      obtain ⟨x,rfl⟩ := L.equiv.surjective x
      obtain ⟨y,rfl⟩ := L.equiv.surjective y
      obtain ⟨z,rfl⟩ := L.equiv.surjective z
      simp only [Equiv.symm_apply_apply]
      intro h
      obtain ⟨u,v⟩ := (L.occurs x y z).mp h
      exact Prod.ext (a.mul_degree _ _ _ u) (b.mul_degree _ _ _ v) }
  have onto : Function.Surjective d.degree := by
    rintro ⟨x,y⟩
    obtain ⟨i,rfl⟩ := fusionUniversalGrading_faithful k C x
    obtain ⟨j,rfl⟩ := fusionUniversalGrading_faithful k D y
    exact ⟨L.equiv (i,j),by simp only [d,Equiv.symm_apply_apply]; rfl⟩
  let : IsCyclic (fusionUniversalGradingGroup k E) := by
    have e := gen.closure_degrees k
    rw [Set.image_singleton,← Subgroup.zpowers_eq_closure] at e
    exact isCyclic_iff_exists_zpowers_eq_top.mpr ⟨_,e⟩
  let : IsCyclic (U × V) := isCyclic_of_surjective _ (d.lift_surjective _ onto)
  let : Finite U := fusionUniversalGradingGroup_finite k C
  let : Finite V := fusionUniversalGradingGroup_finite k D
  exact coprime_card_of_isCyclic_prod _ _

theorem generates_iff (i : SimpleClass C) (j : SimpleClass D) :
    TensorGenerates {L.equiv (i,j)} ↔ TensorGenerates {i} ∧ TensorGenerates {j} ∧
      (Nat.card U).Coprime (Nat.card V) := by
  refine ⟨fun gen => ?_,fun ⟨a,b,c⟩ => L.generates_of_coprime a b c⟩
  let P : PairSupport (R) (S) := {
    rel := fun x y => (R).Generated {i} x ∧ (S).Generated {j} y
    unit := ⟨fusionUnitClass k,fusionUnitClass k,fusionClassBasis_unit k,fusionClassBasis_unit k,
      .unit (by rw [← show (R).basis (fusionUnitClass k) = 1 from fusionClassBasis_unit k]; simp),
      .unit (by rw [← show (S).basis (fusionUnitClass k) = 1 from fusionClassBasis_unit k]; simp)⟩
    dual := fun h => ⟨.dual h.1,.dual h.2⟩
    mul := fun h f m n => ⟨.mul h.1 f.1 m,.mul h.2 f.2 n⟩ }
  let W := L.subcategory P
  have full : W.property = ⊤ := gen _ W.isTensor (by
    rintro z (rfl : z = L.equiv (i,j))
    exact (W.simple_rep _).mpr ((L.mem_subcategory P _ _).mpr ⟨.of_mem rfl,.of_mem rfl⟩))
  have all (x y) : P.rel x y := (L.mem_subcategory P _ _).mp
    ((W.simple_rep _).mp (by rw [full]; trivial))
  exact ⟨(tensorGenerates_iff_generated k _).mpr (fun x => (all x j).1),
    (tensorGenerates_iff_generated k _).mpr (fun y => (all i y).2),L.coprime_of_generator gen⟩

end PairLabels
namespace DeligneTensorProduct
attribute [local instance] fusionProductCategory
universe u
variable (k : Type u) [Field k] [IsAlgClosed k] {C D : Type (u+1)}
    [Category.{u} C] [Category.{u} D] [FusionCategory k C] [FusionCategory k D]
    [Fintype (SimpleClass C)] [Fintype (SimpleClass D)]

/-- Natale 4.6 with converse. Both factors must be faithful and their
universal groups must have coprime orders. -/
theorem simple_pair_generator_iff (X : C) (Y : D) [Simple X] [Simple Y] :
    Simple ((purePairs k C D).obj (X,Y)) ∧
    (IsTensorGenerator ((purePairs k C D).obj (X,Y)) ↔
      IsTensorGenerator X ∧ IsTensorGenerator Y ∧
      (Nat.card (fusionUniversalGradingGroup k C)).Coprime
        (Nat.card (fusionUniversalGradingGroup k D))) := by
  let := SimpleClass.fintype k (FusionProduct k C D)
  let L := pairLabels k C D
  let p := (SimpleClass.of X,SimpleClass.of Y)
  let e : (L.equiv p).rep ≅ (purePairs k C D).obj (X,Y) :=
    pairRep k C D p ≪≫ (purePairs k C D).mapIso
      ((SimpleClass.repOfIso X).prod (SimpleClass.repOfIso Y))
  let := Simple.of_iso e.symm
  refine ⟨inferInstance,?_⟩
  have eq : SimpleClass.of ((purePairs k C D).obj (X,Y)) = L.equiv p :=
    (SimpleClass.of_eq_iff.mpr ⟨e.symm⟩).trans (SimpleClass.of_rep _)
  rw [isTensorGenerator_iff_singleton k,isTensorGenerator_iff_singleton k X,
    isTensorGenerator_iff_singleton k Y,eq]
  exact L.generates_iff _ _

end DeligneTensorProduct
end CatLib
