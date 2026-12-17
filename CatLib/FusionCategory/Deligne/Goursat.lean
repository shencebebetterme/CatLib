/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-18 00:00:14 +08:00
-/
module

public import CatLib.FusionCategory.Deligne.PairLabels
public import CatLib.FusionCategory.Grading.DeligneLabels
public import CatLib.CategoryTheory.Abelian.DeligneProjectiveCovers

/-! # Goursat's lemma for fusion subcategories of a Deligne product -/

@[expose] public section
noncomputable section
namespace CatLib
open CategoryTheory MonoidalCategory Limits
open scoped Classical
attribute [local instance] Abelian.hasFiniteBiproducts
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000
variable {k : Type*} [Field k] [IsAlgClosed k] {C D E : Type*} [Category* C] [Category* D]
  [Category* E] [FusionCategory k C] [FusionCategory k D] [FusionCategory k E]
  [Fintype (SimpleClass C)] [Fintype (SimpleClass D)] [Fintype (SimpleClass E)]
local notation "R" => fusionBasedRingData (C := C) k
local notation "S" => fusionBasedRingData (C := D) k
local notation "T" => fusionBasedRingData (C := E) k
section
namespace PairLabels
variable (L : PairLabels k C D E)

def fiberProduct {G : Type*} [Group G] (d : Subgrading (R) G) (f : Subgrading (S) G) :
    ClosedSimpleClasses k E := L.subcategory (d.fiberProduct f)

/-- The canonical grading data recover the given fusion subcategory. -/
theorem goursat (U : ClosedSimpleClasses k E) :
    L.fiberProduct (L.support U).fst (L.support U).snd = U := by
  rw [fiberProduct,PairSupport.fiberProduct_eq]
  exact L.supportEquiv.left_inv U

/-- Two data give the same subcategory precisely when they agree up to
one common relabelling of the grading group. -/
theorem goursat_unique {G H : Type*} [Group G] [Group H]
    (d : Subgrading (R) G) (f : Subgrading (S) G) (d' : Subgrading (R) H) (f' : Subgrading (S) H) :
    L.fiberProduct d f = L.fiberProduct d' f' ↔ d.SameData f d' f' :=
  L.supportEquiv.symm.injective.eq_iff.trans (d.fiberProduct_eq_iff f d' f')

end PairLabels
end

namespace DeligneTensorProduct
attribute [local instance] fusionProductCategory
open Functor.Monoidal
universe u
variable (k : Type u) [Field k] [IsAlgClosed k] (C D : Type (u+1))
    [Category.{u} C] [Category.{u} D] [FusionCategory k C] [FusionCategory k D]
local notation "Q" => FusionProduct k C D
local notation "J" => ofFusion k C D
local notation "F" => purePairs k C D

/-- A chosen simple of the matrix model is isomorphic to the pure pair. -/
def pairRep (p : SimpleClass C × SimpleClass D) :
    ((J).exteriorSimpleEquiv p).rep ≅ (F).obj (p.1.rep,p.2.rep) :=
  (J).exteriorSimpleRepIso p ≪≫ (ofFusionExteriorIso k C D).app _

theorem pairFusion (i j l : SimpleClass C × SimpleClass D) :
    fusionMultiplicity k ((J).exteriorSimpleEquiv i).rep ((J).exteriorSimpleEquiv j).rep
      ((J).exteriorSimpleEquiv l).rep =
      fusionMultiplicity k i.1.rep j.1.rep l.1.rep * fusionMultiplicity k i.2.rep j.2.rep l.2.rep := by
  let w := (pairRep k C D i ⊗ᵢ pairRep k C D j) ≪≫
    μIso (F) (i.1.rep,i.2.rep) (j.1.rep,j.2.rep) ≪≫ (ofFusionExteriorIso k C D).symm.app _
  exact (Linear.homCongr k ((J).exteriorSimpleRepIso l) w).finrank_eq.trans
    (((J).exteriorHomEquiv l.1.rep (i.1.rep ⊗ j.1.rep) l.2.rep (i.2.rep ⊗ j.2.rep)).finrank_eq.symm.trans
      Module.finrank_tensorProduct)

variable [Fintype (SimpleClass C)] [Fintype (SimpleClass D)] [Fintype (SimpleClass (FusionProduct k C D))]

/-- Simple-pair coordinates for Nikshych's Theorem 2.2. -/
def pairLabels : PairLabels k C D Q where
  equiv := (J).exteriorSimpleEquiv
  unit := by
    let p := (fusionUnitClass (C := C) k,fusionUnitClass (C := D) k)
    have e : ((J).exteriorSimpleEquiv p).rep ≅ (fusionUnitClass (C := Q) k).rep :=
      pairRep k C D p ≪≫ (F).mapIso ((fusionUnitClassRepIso k).prod (fusionUnitClassRepIso k)) ≪≫
        (εIso (F)).symm ≪≫ (fusionUnitClassRepIso k).symm
    simpa only [SimpleClass.of_rep] using SimpleClass.of_eq_iff.mpr ⟨e⟩
  fusion := pairFusion k C D

/-- Nikshych, Theorem 2.2, existence for the Deligne tensor product. -/
theorem goursat (U : ClosedSimpleClasses k Q) :
    let L := pairLabels k C D
    L.fiberProduct (L.support U).fst (L.support U).snd = U :=
  (pairLabels k C D).goursat U

end DeligneTensorProduct
end CatLib
