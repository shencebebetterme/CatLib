/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 01:37:20 +08:00
-/
module

public import CatLib.FusionCategory.Grothendieck.RealizationClasses
public import CatLib.FusionCategory.Grothendieck.TableLabels
public import CatLib.FusionCategory.Deligne.Goursat

/-! # Labels and structure constants for products of realized fusion tables

The matrix Deligne product has one simple for each pair of labels. The
two unit sections pick out the rows through the corresponding unit.
-/

@[expose] public section
noncomputable section
namespace CatLib.FusionTable.Realization
open CategoryTheory MonoidalCategory DeligneTensorProduct
universe u
attribute [local instance] Abelian.hasFiniteBiproducts fusionProductCategory
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 650000
set_option synthInstance.maxSize 4096

variable {k : Type u} [Field k] [IsAlgClosed k] {n m r : ℕ}
    {t : FusionTable n} {s : FusionTable m} {a b d e}
    {h : t.Laws a d} {g : s.Laws b e}
    (A : Realization.{u+1,u,u} k h) (B : Realization.{u+1,u,u} k g)

/-- The original numberings and the exterior product determine a labeling. -/
def exteriorLabels : (Fin n × Fin m) ≃ SimpleClass (FusionProduct k A.C B.C) :=
  (A.labels.prodCongr B.labels).trans (ofFusion k A.C B.C).exteriorSimpleEquiv

theorem exteriorTable (p : Fin r ≃ Fin n × Fin m) (i j l : Fin r) :
    categoryTable k (p.trans (A.exteriorLabels B)) i j l =
      t (p i).1 (p j).1 (p l).1 * s (p i).2 (p j).2 (p l).2 := by
  conv_rhs => rw [← A.table_eq,← B.table_eq]
  exact pairFusion k A.C B.C (A.labels (p i).1,B.labels (p i).2)
    (A.labels (p j).1,B.labels (p j).2) (A.labels (p l).1,B.labels (p l).2)

def unitIso : (A.labels a).rep ≅ 𝟙_ A.C :=
  eqToIso (congrArg SimpleClass.rep (h.simple_labels k A.labels A.table_eq).1) ≪≫
    fusionUnitClassRepIso k

def left_iso (i : Fin n) :
    (leftFactor k A.C B.C).obj (A.labels i).rep ≅ (A.exteriorLabels B (i,b)).rep :=
  (purePairs k A.C B.C).mapIso ((Iso.refl _).prod B.unitIso.symm) ≪≫
    (pairRep k A.C B.C (A.labels i,B.labels b)).symm

def right_iso (j : Fin m) :
    (rightFactor k A.C B.C).obj (B.labels j).rep ≅ (A.exteriorLabels B (a,j)).rep :=
  (purePairs k A.C B.C).mapIso (A.unitIso.symm.prod (Iso.refl _)) ≪≫
    (pairRep k A.C B.C (A.labels a,B.labels j)).symm

end CatLib.FusionTable.Realization
